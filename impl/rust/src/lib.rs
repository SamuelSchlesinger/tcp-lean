#![no_std]
#![allow(clippy::missing_safety_doc)]

#[cfg(feature = "api")]
pub mod api;

pub const NIN: usize = 128;
pub const NREGS: usize = 16384;

#[repr(C)]
pub struct Workspace {
    pub regs: [u32; NREGS],
    pub mem: [u8; 8192],
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn bb32(mut x: u32) -> u32 {
    core::arch::asm!("/* {0:w} */", inout(reg) x, options(nomem, nostack, preserves_flags));
    x
}

#[cfg(target_arch = "aarch64")]
#[inline(always)]
unsafe fn bb64(mut x: u64) -> u64 {
    core::arch::asm!("/* {0} */", inout(reg) x, options(nomem, nostack, preserves_flags));
    x
}

#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
unsafe fn bb32(x: u32) -> u32 { core::hint::black_box(x) }

#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
unsafe fn bb64(x: u64) -> u64 { core::hint::black_box(x) }

#[inline(always)]
unsafe fn do_copy(mem: *mut u8, so: u64, dn: u64, ln: u64) {
    let sp = mem.add(bb64(so) as usize);
    let dp = mem.add(bb64(dn) as usize);
    let ln = bb64(ln);
    let mut j: u64 = 0;
    while j < ln {
        let jj = bb64(j) as usize;
        let v = *sp.add(jj);
        *dp.add(jj) = bb32(v as u32) as u8;
        j = (jj as u64).wrapping_add(1);
    }
}

#[no_mangle]
pub unsafe extern "C" fn tcp_exec(ws: *mut Workspace, code: *const u64) {
    let n = bb64(*code);
    let regs = core::ptr::addr_of_mut!((*ws).regs) as *mut u32;
    let base = code.add(1);
    let mut i: u64 = 0;
    while i < n {
        let ii = bb64(i) as usize;
        let ins = *base.add(ii);
        let op = (ins & 0x7) as u32;
        let va = bb32(*regs.add(((ins >> 16) & 0x3fff) as usize));
        let vb = bb32(*regs.add(((ins >> 32) & 0x3fff) as usize));
        let vc = bb32(*regs.add(((ins >> 48) & 0x3fff) as usize));
        let imm = bb32((ins >> 32) as u32);
        let mut r = bb32(if va != 0 { vb } else { vc });
        r = bb32(if op == 0 { imm } else { r });
        r = bb32(if op == 1 { va.wrapping_add(vb) } else { r });
        r = bb32(if op == 2 { va.wrapping_sub(vb) } else { r });
        r = bb32(if op == 3 { va & vb } else { r });
        r = bb32(if op == 4 { va | vb } else { r });
        r = bb32(if op == 5 { if va < vb { 1 } else { 0 } } else { r });
        r = bb32(if op == 6 { if va == vb { 1 } else { 0 } } else { r });
        *regs.add(NIN + ii) = r;
        i = (ii as u64).wrapping_add(1);
    }
    let mut k: u64 = 0;
    while k < 128 {
        let kk = bb64(k) as usize;
        *regs.add(kk) = bb32(*regs.add(n as usize + kk));
        k = (kk as u64).wrapping_add(1);
    }
    let mem = core::ptr::addr_of_mut!((*ws).mem) as *mut u8;
    do_copy(mem, *regs.add(120) as u64, *regs.add(121) as u64, *regs.add(122) as u64);
    do_copy(mem, *regs.add(123) as u64, *regs.add(124) as u64, *regs.add(125) as u64);
}
