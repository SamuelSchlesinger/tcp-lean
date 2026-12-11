/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process

/-!
# Syscall Family Dispatch Equivalence and Bundle Regression Tests

Proves pointwise equivalence between table-driven `Syscall.standard` (`Syscall.dispatch
Syscall.standardTable`) and a reference 32-way `if`/`else if` dispatch, together with fail-closed
trap checks for minimal syscall bundles (`Syscall.stdioCli`, `Syscall.fileIo`, `Syscall.poll`,
`Syscall.alloc`).
-/

@[expose] public section

namespace Arm64.Testing.Regression.SyscallFamilies

open Arm64

/-- Reference 32-syscall relational `if`/`else if` dispatch corresponding to `Syscall.standard`. -/
def legacySyscallRel (s s' : State) : Prop :=
  let nr := s.readReg64 Reg.x8
  if nr == SYS_IOCTL then SvcRel.ofFn execIoctl s s'
  else if nr == SYS_OPENAT then SvcRel.ofFn execOpenat s s'
  else if nr == SYS_CLOSE then SvcRel.ofFn execClose s s'
  else if nr == SYS_LSEEK then SvcRel.ofFn execLseek s s'
  else if nr == SYS_READ then SvcRel.ofFn (fun s => execReadCommon s false) s s'
  else if nr == SYS_WRITE then SvcRel.ofFn execWrite s s'
  else if nr == SYS_READV then SvcRel.ofFn execReadv s s'
  else if nr == SYS_WRITEV then SvcRel.ofFn execWritev s s'
  else if nr == SYS_PREAD64 then SvcRel.ofFn (fun s => execReadCommon s true) s s'
  else if nr == SYS_PPOLL then SvcRel.ofFn execPpoll s s'
  else if nr == SYS_FSTAT then SvcRel.ofFn execFstat s s'
  else if nr == SYS_CLOCK_GETTIME then execClockGettimeRel s s'
  else if nr == SYS_BRK then SvcRel.ofFn execBrk s s'
  else if nr == SYS_MUNMAP then SvcRel.ofFn execMunmap s s'
  else if nr == SYS_MREMAP then execMremapRel s s'
  else if nr == SYS_MMAP then execMmapRel s s'
  else if nr == SYS_MPROTECT then SvcRel.ofFn execMprotect s s'
  else if nr == SYS_MADVISE then SvcRel.ofFn execMadvise s s'
  else if nr == SYS_GETRANDOM then execGetrandomRel s s'
  else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then
    SvcRel.ofFn execExit s s'
  else if nr == SYS_SET_TID_ADDRESS then SvcRel.ofFn execSetTidAddress s s'
  else if nr == SYS_FUTEX then SvcRel.ofFn execFutex s s'
  else if nr == SYS_SCHED_GETAFFINITY then execSchedGetaffinityRel s s'
  else if nr == SYS_FCNTL then SvcRel.ofFn execFcntl s s'
  else if nr == SYS_GETPID || nr == SYS_GETTID then SvcRel.ofFn execGetpid s s'
  else if nr == SYS_SIGALTSTACK then SvcRel.ofFn execSigaltstack s s'
  else if nr == SYS_RT_SIGPROCMASK then SvcRel.ofFn execRtSigprocmask s s'
  else if nr == SYS_RT_SIGACTION then SvcRel.ofFn execRtSigaction s s'
  else if nr == SYS_TKILL then SvcRel.ofFn execTkill s s'
  else if nr == SYS_TGKILL then SvcRel.ofFn execTgkill s s'
  else
    s' = s.setStatus (.Exception "unmodeled syscall (svc)")

private theorem ne_beq_false {a b : BitVec 64} (h : a ≠ b) :
    (a == b) = false ∧ (b == a) = false :=
  ⟨beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h.symm⟩

private theorem dispatch_standard_eq_ite (s s' : State) (nr : BitVec 64)
    (f_readCommon : Bool → Syscall.SyscallRel)
    (f_write f_readv f_writev f_exit f_fcntl f_ioctl f_openat f_close f_lseek f_fstat f_ppoll
     f_brk f_munmap f_mremap f_mmap f_mprotect f_madvise f_tkill f_tgkill f_sigaltstack
     f_rtSigaction f_rtSigprocmask f_clockGettime f_getrandom
     f_setTidAddress f_futex f_schedGetaffinity f_getpid f_unmodeled : Syscall.SyscallRel) :
    (match
      ([(SYS_READ, f_readCommon false), (SYS_WRITE, f_write),
        (SYS_READV, f_readv), (SYS_WRITEV, f_writev),
        (SYS_EXIT, f_exit), (SYS_EXIT_GROUP, f_exit)] ++
       [(SYS_FCNTL, f_fcntl), (SYS_IOCTL, f_ioctl), (SYS_OPENAT, f_openat), (SYS_CLOSE, f_close),
        (SYS_LSEEK, f_lseek), (SYS_PREAD64, f_readCommon true), (SYS_FSTAT, f_fstat)] ++
       [(SYS_PPOLL, f_ppoll)] ++
       [(SYS_BRK, f_brk), (SYS_MUNMAP, f_munmap), (SYS_MREMAP, f_mremap), (SYS_MMAP, f_mmap),
        (SYS_MPROTECT, f_mprotect), (SYS_MADVISE, f_madvise)] ++
       [(SYS_TKILL, f_tkill), (SYS_TGKILL, f_tgkill), (SYS_SIGALTSTACK, f_sigaltstack),
        (SYS_RT_SIGACTION, f_rtSigaction), (SYS_RT_SIGPROCMASK, f_rtSigprocmask)] ++
       [(SYS_CLOCK_GETTIME, f_clockGettime)] ++
       [(SYS_GETRANDOM, f_getrandom)] ++
       [(SYS_SET_TID_ADDRESS, f_setTidAddress), (SYS_FUTEX, f_futex),
        (SYS_SCHED_GETAFFINITY, f_schedGetaffinity),
        (SYS_GETPID, f_getpid), (SYS_GETTID, f_getpid)]).find? (·.1 == nr) with
     | some (_, h) => h s s'
     | none        => f_unmodeled s s') =
    (if nr == SYS_IOCTL then f_ioctl s s'
     else if nr == SYS_OPENAT then f_openat s s'
     else if nr == SYS_CLOSE then f_close s s'
     else if nr == SYS_LSEEK then f_lseek s s'
     else if nr == SYS_READ then f_readCommon false s s'
     else if nr == SYS_WRITE then f_write s s'
     else if nr == SYS_READV then f_readv s s'
     else if nr == SYS_WRITEV then f_writev s s'
     else if nr == SYS_PREAD64 then f_readCommon true s s'
     else if nr == SYS_PPOLL then f_ppoll s s'
     else if nr == SYS_FSTAT then f_fstat s s'
     else if nr == SYS_CLOCK_GETTIME then f_clockGettime s s'
     else if nr == SYS_BRK then f_brk s s'
     else if nr == SYS_MUNMAP then f_munmap s s'
     else if nr == SYS_MREMAP then f_mremap s s'
     else if nr == SYS_MMAP then f_mmap s s'
     else if nr == SYS_MPROTECT then f_mprotect s s'
     else if nr == SYS_MADVISE then f_madvise s s'
     else if nr == SYS_GETRANDOM then f_getrandom s s'
     else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then f_exit s s'
     else if nr == SYS_SET_TID_ADDRESS then f_setTidAddress s s'
     else if nr == SYS_FUTEX then f_futex s s'
     else if nr == SYS_SCHED_GETAFFINITY then f_schedGetaffinity s s'
     else if nr == SYS_FCNTL then f_fcntl s s'
     else if nr == SYS_GETPID || nr == SYS_GETTID then f_getpid s s'
     else if nr == SYS_SIGALTSTACK then f_sigaltstack s s'
     else if nr == SYS_RT_SIGPROCMASK then f_rtSigprocmask s s'
     else if nr == SYS_RT_SIGACTION then f_rtSigaction s s'
     else if nr == SYS_TKILL then f_tkill s s'
     else if nr == SYS_TGKILL then f_tgkill s s'
     else f_unmodeled s s') := by
  by_cases h1 : nr = SYS_IOCTL
  · subst h1; rfl
  · by_cases h2 : nr = SYS_OPENAT
    · subst h2; rfl
    · by_cases h3 : nr = SYS_CLOSE
      · subst h3; rfl
      · by_cases h4 : nr = SYS_LSEEK
        · subst h4; rfl
        · by_cases h5 : nr = SYS_READ
          · subst h5; rfl
          · by_cases h6 : nr = SYS_WRITE
            · subst h6; rfl
            by_cases h6a : nr = SYS_READV
            · subst h6a; rfl
            · by_cases h6b : nr = SYS_WRITEV
              · subst h6b; rfl
              · by_cases h7 : nr = SYS_PREAD64
                · subst h7; rfl
                · by_cases h8 : nr = SYS_PPOLL
                  · subst h8; rfl
                  · by_cases h9 : nr = SYS_FSTAT
                    · subst h9; rfl
                    · by_cases h10 : nr = SYS_CLOCK_GETTIME
                      · subst h10; rfl
                      · by_cases h11 : nr = SYS_BRK
                        · subst h11; rfl
                        · by_cases h12 : nr = SYS_MUNMAP
                          · subst h12; rfl
                          · by_cases h12b : nr = SYS_MREMAP
                            · subst h12b; rfl
                            · by_cases h13 : nr = SYS_MMAP
                              · subst h13; rfl
                              · by_cases h14 : nr = SYS_MPROTECT
                                · subst h14; rfl
                                · by_cases h15 : nr = SYS_MADVISE
                                  · subst h15; rfl
                                  · by_cases h16 : nr = SYS_GETRANDOM
                                    · subst h16; rfl
                                    · by_cases h17 : nr = SYS_EXIT
                                      · subst h17; rfl
                                      · by_cases h18 : nr = SYS_EXIT_GROUP
                                        · subst h18; rfl
                                        · by_cases h19 : nr = SYS_SET_TID_ADDRESS
                                          · subst h19; rfl
                                          · by_cases h19b : nr = SYS_FUTEX
                                            · subst h19b; rfl
                                            · by_cases h20 : nr = SYS_SCHED_GETAFFINITY
                                              · subst h20; rfl
                                              · by_cases h21 : nr = SYS_FCNTL
                                                · subst h21; rfl
                                                · by_cases h22 : nr = SYS_GETPID
                                                  · subst h22; rfl
                                                  · by_cases h23 : nr = SYS_GETTID
                                                    · subst h23; rfl
                                                    · by_cases h23b : nr = SYS_SIGALTSTACK
                                                      · subst h23b; rfl
                                                      · by_cases h24 : nr = SYS_RT_SIGPROCMASK
                                                        · subst h24; rfl
                                                        · by_cases h25 : nr = SYS_RT_SIGACTION
                                                          · subst h25; rfl
                                                          · by_cases h26 : nr = SYS_TKILL
                                                            · subst h26; rfl
                                                            · by_cases h27 : nr = SYS_TGKILL
                                                              · subst h27; rfl
                                                              · dsimp only [List.append_assoc,
                                                                  List.cons_append, List.nil_append,
                                                                  List.find?]
                                                                rw [(ne_beq_false h1).1, (ne_beq_false h1).2,
                                                                    (ne_beq_false h2).1, (ne_beq_false h2).2,
                                                                    (ne_beq_false h3).1, (ne_beq_false h3).2,
                                                                    (ne_beq_false h4).1, (ne_beq_false h4).2,
                                                                    (ne_beq_false h5).1, (ne_beq_false h5).2,
                                                                    (ne_beq_false h6).1, (ne_beq_false h6).2,
                                                                    (ne_beq_false h6a).1, (ne_beq_false h6a).2,
                                                                    (ne_beq_false h6b).1, (ne_beq_false h6b).2,
                                                                    (ne_beq_false h7).1, (ne_beq_false h7).2,
                                                                    (ne_beq_false h8).1, (ne_beq_false h8).2,
                                                                    (ne_beq_false h9).1, (ne_beq_false h9).2,
                                                                    (ne_beq_false h10).1, (ne_beq_false h10).2,
                                                                    (ne_beq_false h11).1, (ne_beq_false h11).2,
                                                                    (ne_beq_false h12).1, (ne_beq_false h12).2,
                                                                    (ne_beq_false h12b).1, (ne_beq_false h12b).2,
                                                                    (ne_beq_false h13).1, (ne_beq_false h13).2,
                                                                    (ne_beq_false h14).1, (ne_beq_false h14).2,
                                                                    (ne_beq_false h15).1, (ne_beq_false h15).2,
                                                                    (ne_beq_false h16).1, (ne_beq_false h16).2,
                                                                    (ne_beq_false h17).1, (ne_beq_false h17).2,
                                                                    (ne_beq_false h18).1, (ne_beq_false h18).2,
                                                                    (ne_beq_false h19).1, (ne_beq_false h19).2,
                                                                    (ne_beq_false h19b).1, (ne_beq_false h19b).2,
                                                                    (ne_beq_false h20).1, (ne_beq_false h20).2,
                                                                    (ne_beq_false h21).1, (ne_beq_false h21).2,
                                                                    (ne_beq_false h22).1, (ne_beq_false h22).2,
                                                                    (ne_beq_false h23).1, (ne_beq_false h23).2,
                                                                    (ne_beq_false h23b).1, (ne_beq_false h23b).2,
                                                                    (ne_beq_false h24).1, (ne_beq_false h24).2,
                                                                    (ne_beq_false h25).1, (ne_beq_false h25).2,
                                                                    (ne_beq_false h26).1, (ne_beq_false h26).2,
                                                                    (ne_beq_false h27).1, (ne_beq_false h27).2]
                                                                rfl

/-- `Syscall.standard` agrees on every `(s, s')` with the 32-way `legacySyscallRel` dispatch. -/
theorem standard_eq_legacySyscallRel (s s' : State) :
    Syscall.standard s s' = legacySyscallRel s s' :=
  dispatch_standard_eq_ite s s' (s.readReg64 Reg.x8)
    (fun b => SvcRel.ofFn (fun s => execReadCommon s b))
    (SvcRel.ofFn execWrite) (SvcRel.ofFn execReadv)
    (SvcRel.ofFn execWritev) (SvcRel.ofFn execExit)
    (SvcRel.ofFn execFcntl) (SvcRel.ofFn execIoctl)
    (SvcRel.ofFn execOpenat) (SvcRel.ofFn execClose)
    (SvcRel.ofFn execLseek) (SvcRel.ofFn execFstat)
    (SvcRel.ofFn execPpoll) (SvcRel.ofFn execBrk)
    (SvcRel.ofFn execMunmap) execMremapRel execMmapRel
    (SvcRel.ofFn execMprotect) (SvcRel.ofFn execMadvise)
    (SvcRel.ofFn execTkill) (SvcRel.ofFn execTgkill)
    (SvcRel.ofFn execSigaltstack) (SvcRel.ofFn execRtSigaction)
    (SvcRel.ofFn execRtSigprocmask) execClockGettimeRel execGetrandomRel
    (SvcRel.ofFn execSetTidAddress) (SvcRel.ofFn execFutex)
    execSchedGetaffinityRel (SvcRel.ofFn execGetpid)
    (SvcRel.ofFn (fun s => s.setStatus (.Exception "unmodeled syscall (svc)")))

theorem standard_eq_legacySyscallRel_fun : Syscall.standard = legacySyscallRel :=
  funext fun s => funext fun s' => standard_eq_legacySyscallRel s s'

/-- Linux AArch64 syscall numbers for `ppoll` (`73`), `brk` (`214`), `mremap` (`216`), and
    `mmap` (`222`). -/
theorem allocator_and_poll_nr_values :
    SYS_PPOLL = 73#64 ∧ SYS_BRK = 214#64 ∧ SYS_MREMAP = 216#64 ∧ SYS_MMAP = 222#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Syscall.stdioCli` traps fail-closed on `__NR_mmap` (`222#64`). -/
theorem stdioCli_traps_mmap (s s' : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.stdioCli s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  rw [show Syscall.stdioCli s s' = Syscall.dispatch Syscall.stdioTable s s' from rfl]
  simp [Syscall.stdioTable, Syscall.dispatch, List.find?, h,
    SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP]

/-- `Syscall.fileIo` traps fail-closed on `__NR_mmap` (`222#64`). -/
theorem fileIo_traps_mmap (s s' : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.fileIo s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  rw [show Syscall.fileIo s s' = Syscall.dispatch Syscall.fileIoTable s s' from rfl]
  simp [Syscall.fileIoTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.dispatch, List.find?, h, SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP,
    SYS_OPENAT, SYS_CLOSE, SYS_LSEEK, SYS_PREAD64,
    SYS_FSTAT, SYS_FCNTL, SYS_IOCTL]

theorem fileIo_traps_brk (s s' : State) (h : s.readReg64 Reg.x8 = 214#64) :
    Syscall.fileIo s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  rw [show Syscall.fileIo s s' = Syscall.dispatch Syscall.fileIoTable s s' from rfl]
  simp [Syscall.fileIoTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.dispatch, List.find?, h, SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP,
    SYS_OPENAT, SYS_CLOSE, SYS_LSEEK, SYS_PREAD64,
    SYS_FSTAT, SYS_FCNTL, SYS_IOCTL]

/-- `Syscall.poll` dispatches `SYS_PPOLL` (`73#64`) to `execPpoll`. -/
theorem poll_dispatches_ppoll (s s' : State) (h : s.readReg64 Reg.x8 = SYS_PPOLL) :
    Syscall.poll s s' = (s' = execPpoll s) := by
  rw [show Syscall.poll s s' = Syscall.dispatch Syscall.pollTable s s' from rfl]
  simp [Syscall.pollTable, Syscall.dispatch, SvcRel.ofFn, h]

theorem poll_traps_mmap (s s' : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.poll s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  rw [show Syscall.poll s s' = Syscall.dispatch Syscall.pollTable s s' from rfl]
  simp [Syscall.pollTable, Syscall.dispatch, List.find?, h, SYS_PPOLL]

/-- `Syscall.alloc` dispatches `SYS_MREMAP` (`216#64`) to `execMremapRel`. -/
theorem alloc_dispatches_mremap (s s' : State) (h : s.readReg64 Reg.x8 = SYS_MREMAP) :
    Syscall.alloc s s' = execMremapRel s s' := by
  rw [show Syscall.alloc s s' = Syscall.dispatch Syscall.allocTable s s' from rfl]
  simp [Syscall.allocTable, Syscall.dispatch, List.find?, h,
    SYS_BRK, SYS_MUNMAP, SYS_MREMAP]

theorem alloc_traps_openat (s s' : State) (h : s.readReg64 Reg.x8 = SYS_OPENAT) :
    Syscall.alloc s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  rw [show Syscall.alloc s s' = Syscall.dispatch Syscall.allocTable s s' from rfl]
  simp [Syscall.allocTable, Syscall.dispatch, List.find?, h,
    SYS_OPENAT, SYS_MMAP, SYS_MUNMAP, SYS_MREMAP, SYS_MPROTECT, SYS_MADVISE, SYS_BRK]

theorem alloc_traps_ppoll (s s' : State) (h : s.readReg64 Reg.x8 = SYS_PPOLL) :
    Syscall.alloc s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  rw [show Syscall.alloc s s' = Syscall.dispatch Syscall.allocTable s s' from rfl]
  simp [Syscall.allocTable, Syscall.dispatch, List.find?, h,
    SYS_PPOLL, SYS_MMAP, SYS_MUNMAP, SYS_MREMAP, SYS_MPROTECT, SYS_MADVISE, SYS_BRK]

end Arm64.Testing.Regression.SyscallFamilies
