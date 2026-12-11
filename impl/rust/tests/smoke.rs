use core::mem::MaybeUninit;
use tcprs::api::*;

const ADDR_A: u32 = 0x0a00_0001;
const ADDR_B: u32 = 0x0a00_0002;
const PORT_A: u16 = 12345;
const PORT_B: u16 = 80;

fn pump(src: &mut TcpEndpoint, dst: &mut TcpEndpoint, out: Out, iss: u32) -> Out {
    if let Some(h) = out.seg {
        let pay = src.out_payload(h.data_len).to_vec();
        dst.handle_segment(&h, &pay, iss).unwrap()
    } else {
        Out::default()
    }
}

fn establish(iss_a: u32, iss_b: u32, rcv_cap_b: u16) -> (Box<TcpEndpoint>, Box<TcpEndpoint>) {
    let mut a = Box::new(TcpEndpoint::new());
    let mut b = Box::new(TcpEndpoint::new());
    let ca = OpenConfig { local_addr: ADDR_A, local_port: PORT_A, ..Default::default() };
    let cb = OpenConfig {
        local_addr: ADDR_B,
        local_port: PORT_B,
        rcv_buf_cap: rcv_cap_b,
        ..Default::default()
    };
    b.open(&cb, OpenMode::Passive { remote: None }, 0).unwrap();
    assert_eq!(b.state(), State::Listen);
    let syn = a.open(&ca, OpenMode::Active { addr: ADDR_B, port: PORT_B }, iss_a).unwrap();
    assert!(syn.seg.unwrap().ctl.syn);
    let sa = pump(&mut a, &mut b, syn, iss_b);
    assert_eq!(b.state(), State::SynReceived);
    let est = pump(&mut b, &mut a, sa, 0);
    assert!(est.signals.established);
    assert!(a.ack_now());
    let ack = a.poll();
    let best = pump(&mut a, &mut b, ack, 0);
    assert!(best.signals.established);
    assert_eq!(a.state(), State::Established);
    assert_eq!(b.state(), State::Established);
    (a, b)
}

#[test]
fn three_way_data_wrap_and_close() {
    let (mut a, mut b) = establish(0xFFFF_FFF0, 5000, BUF_CAP as u16);

    // Send data crossing the 32-bit sequence-number wrap boundary.
    let payload: Vec<u8> = (0..100u8).collect();
    a.send(&payload, false, 0).unwrap();
    let dseg = a.poll();
    assert_eq!(dseg.seg.unwrap().data_len, 100);
    pump(&mut a, &mut b, dseg, 0);
    assert_eq!(b.recv_len(), 100);
    let dack = b.poll();
    pump(&mut b, &mut a, dack, 0);
    assert_eq!(a.send_len(), 0);

    let (got, urg) = b.recv(40).unwrap();
    assert_eq!((got, urg), (40, false));
    assert_eq!(b.out_payload(got), &payload[..40]);
    let (got2, _) = b.recv(1000).unwrap();
    assert_eq!(got2, 60);
    assert_eq!(b.out_payload(got2), &payload[40..]);
    assert_eq!(b.recv(1), Err(TcpError::WouldBlock));

    // Orderly close.
    a.close().unwrap();
    let fin = a.poll();
    assert!(fin.seg.unwrap().ctl.fin);
    let cw = pump(&mut a, &mut b, fin, 0);
    assert!(cw.signals.closing);
    assert_eq!(b.state(), State::CloseWait);
    assert_eq!(b.recv(1), Err(TcpError::ConnectionClosing));
    b.close().unwrap();
    let bfin = b.poll(); // piggybacks ACK + FIN
    pump(&mut b, &mut a, bfin, 0);
    assert_eq!(a.state(), State::TimeWait);
    let fack = a.poll();
    pump(&mut a, &mut b, fack, 0);
    assert_eq!(b.state(), State::Closed);
    a.timeout(TimeoutKind::TimeWait);
    assert_eq!(a.state(), State::Closed);
}

#[test]
fn simultaneous_open_uses_ack_salvage() {
    let mut a = Box::new(TcpEndpoint::new());
    let mut b = Box::new(TcpEndpoint::new());
    let ca = OpenConfig { local_addr: ADDR_A, local_port: PORT_A, ..Default::default() };
    let cb = OpenConfig { local_addr: ADDR_B, local_port: PORT_B, ..Default::default() };
    let syn_a = a.open(&ca, OpenMode::Active { addr: ADDR_B, port: PORT_B }, 100).unwrap();
    let syn_b = b.open(&cb, OpenMode::Active { addr: ADDR_A, port: PORT_A }, 200).unwrap();
    let sa_a = a.handle_segment(&syn_b.seg.unwrap(), &[], 0).unwrap();
    let sa_b = b.handle_segment(&syn_a.seg.unwrap(), &[], 0).unwrap();
    assert_eq!(a.state(), State::SynReceived);
    assert_eq!(b.state(), State::SynReceived);
    let r_a = a.handle_segment(&sa_b.seg.unwrap(), &[], 0).unwrap();
    let r_b = b.handle_segment(&sa_a.seg.unwrap(), &[], 0).unwrap();
    assert_eq!(a.state(), State::Established);
    assert_eq!(b.state(), State::Established);
    assert!(r_a.signals.established && r_b.signals.established);
    assert_eq!((a.snd_una(), a.rcv_nxt()), (101, 201));
    assert_eq!((b.snd_una(), b.rcv_nxt()), (201, 101));
}

#[test]
fn rfc5961_blind_rst_and_syn_challenged_exact_rst_resets() {
    let (a, mut b) = establish(1000, 2000, 1024);
    let rn = b.rcv_nxt();
    assert_eq!(rn, 1001);

    // In-window non-exact RST: connection stays Established, challenge ACK emitted.
    let bad_rst = SegHdr {
        src_addr: ADDR_A, dst_addr: ADDR_B, src_port: PORT_A, dst_port: PORT_B,
        seq: rn.wrapping_add(10), ack_num: 0,
        ctl: Flags { rst: true, ..Default::default() },
        ..Default::default()
    };
    let out = b.handle_segment(&bad_rst, &[], 0).unwrap();
    assert_eq!(b.state(), State::Established);
    let ca = out.seg.expect("expected challenge ACK");
    assert!(ca.ctl.ack && !ca.ctl.rst && ca.ack_num == rn);

    // In-window SYN: connection stays Established, challenge ACK emitted.
    let bad_syn = SegHdr {
        src_addr: ADDR_A, dst_addr: ADDR_B, src_port: PORT_A, dst_port: PORT_B,
        seq: rn, ack_num: a.rcv_nxt(),
        ctl: Flags { syn: true, ..Default::default() },
        ..Default::default()
    };
    let out = b.handle_segment(&bad_syn, &[], 0).unwrap();
    assert_eq!(b.state(), State::Established);
    let ca = out.seg.expect("expected challenge ACK for SYN");
    assert!(ca.ctl.ack && !ca.ctl.rst && ca.ack_num == rn);

    // Exact-match RST: tears down with reset signal.
    let exact_rst = SegHdr { seq: rn, ..bad_rst };
    let out = b.handle_segment(&exact_rst, &[], 0).unwrap();
    assert_eq!(b.state(), State::Closed);
    assert!(out.signals.reset);
}

#[test]
fn retransmit_duplicate_overlap_and_gap() {
    let (mut a, mut b) = establish(10, 20, 1024);
    a.send(b"hello world", false, 0).unwrap();
    let first = a.poll();
    let first_hdr = first.seg.unwrap();
    assert_eq!(first_hdr.data_len, 11);

    // Forward-gap segment (missing "hello "): ignored for data, triggers ACK.
    let gap_hdr = SegHdr {
        seq: first_hdr.seq.wrapping_add(6),
        data_len: 5,
        ..first_hdr
    };
    b.handle_segment(&gap_hdr, b"world", 0).unwrap();
    assert_eq!(b.recv_len(), 0);
    assert!(b.ack_now());

    // Deliver prefix "hello " (6 bytes).
    let pre_hdr = SegHdr { data_len: 6, ..first_hdr };
    b.handle_segment(&pre_hdr, b"hello ", 0).unwrap();
    assert_eq!(b.recv_len(), 6);

    // Retransmit full "hello world" (overlapping first 6 bytes): only "world" appended.
    let retx = a.timeout(TimeoutKind::Retransmission);
    assert_eq!(retx.seg.unwrap().data_len, 11);
    pump(&mut a, &mut b, retx, 0);
    assert_eq!(b.recv_len(), 11);

    // Duplicate delivery is a no-op on buffered bytes.
    b.handle_segment(&first_hdr, b"hello world", 0).unwrap();
    assert_eq!(b.recv_len(), 11);

    let (n, _) = b.recv(64).unwrap();
    assert_eq!(b.out_payload(n), b"hello world");
}

#[test]
fn zero_window_persist_probe_and_reopen() {
    let (mut a, mut b) = establish(300, 400, 8);
    a.send(b"123456789", false, 0).unwrap();
    let s1 = a.poll();
    assert_eq!(s1.seg.unwrap().data_len, 8);
    pump(&mut a, &mut b, s1, 0);
    assert_eq!(b.rcv_wnd(), 0);
    let zack = b.poll();
    assert_eq!(zack.seg.unwrap().window, 0);
    pump(&mut b, &mut a, zack, 0);
    assert_eq!(a.snd_wnd(), 0);
    assert_eq!(a.send_len(), 1);

    // Cannot send while window is 0 without persist override.
    assert!(a.poll().seg.is_none());
    // Persist timeout sets swsOverride; next poll emits a 1-byte probe.
    assert!(a.timeout(TimeoutKind::Persist).seg.is_none());
    let probe = a.poll();
    assert_eq!(probe.seg.unwrap().data_len, 1);
    pump(&mut a, &mut b, probe, 0);
    // Receiver buffer is full, so probe byte is not accepted.
    assert_eq!(b.recv_len(), 8);

    // Draining receiver reopens window and retransmitting delivers final byte.
    let (n, _) = b.recv(8).unwrap();
    assert_eq!(b.out_payload(n), b"12345678");
    assert_eq!(b.rcv_wnd(), 8);
    let wupd = b.poll();
    pump(&mut b, &mut a, wupd, 0);
    assert_eq!(a.snd_wnd(), 8);
    let retx = a.timeout(TimeoutKind::Retransmission);
    pump(&mut a, &mut b, retx, 0);
    let (n2, _) = b.recv(8).unwrap();
    assert_eq!(b.out_payload(n2), b"9");
}

#[test]
fn urgent_data_and_active_abort() {
    let (mut a, mut b) = establish(700, 800, 512);
    a.send(b"ABCD", true, 0).unwrap();
    let seg = a.poll();
    assert!(seg.seg.unwrap().ctl.urg);
    let out = pump(&mut a, &mut b, seg, 0);
    assert!(out.signals.urgent);

    // Partial read leaves urgent data remaining; finishing read clears it.
    let (n1, urg1) = b.recv(2).unwrap();
    assert_eq!((b.out_payload(n1), urg1), (&b"AB"[..], true));
    let (n2, urg2) = b.recv(2).unwrap();
    assert_eq!((b.out_payload(n2), urg2), (&b"CD"[..], false));

    // Active abort sends RST and resets peer.
    let rst = a.abort().unwrap();
    assert_eq!(a.state(), State::Closed);
    assert!(rst.seg.unwrap().ctl.rst);
    let bout = pump(&mut a, &mut b, rst, 0);
    assert_eq!(b.state(), State::Closed);
    assert!(bout.signals.reset);
}

#[test]
fn errors_and_init_uninit() {
    let mut slot: Box<MaybeUninit<TcpEndpoint>> = Box::new(MaybeUninit::uninit());
    let ep = TcpEndpoint::init_uninit(&mut slot);
    let fresh = Box::new(TcpEndpoint::new());
    assert_eq!(ep.as_workspace().regs, fresh.as_workspace().regs);
    assert_eq!(ep.as_workspace().mem, fresh.as_workspace().mem);
    assert_eq!(ep.status(), Err(TcpError::DoesNotExist));
    assert_eq!(ep.abort(), Err(TcpError::DoesNotExist));
    assert_eq!(ep.close(), Err(TcpError::DoesNotExist));
    assert_eq!(ep.send(b"hi", false, 0), Err(TcpError::DoesNotExist));
    assert_eq!(ep.recv(10), Err(TcpError::DoesNotExist));
}
