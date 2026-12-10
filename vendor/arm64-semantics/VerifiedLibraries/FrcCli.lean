/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.Pure
public import VerifiedLibraries.FrcCli.Proofs.RuntimeDeps
public import VerifiedLibraries.FrcCli.Proofs.ReadWrite
public import VerifiedLibraries.FrcCli.Proofs.InitLibc
public import VerifiedLibraries.FrcCli.Proofs.Streq
public import VerifiedLibraries.FrcCli.Proofs.WriteAll
public import VerifiedLibraries.FrcCli.Proofs.Iface
public import VerifiedLibraries.FrcCli.Proofs.ReadAll
public import VerifiedLibraries.FrcCli.Proofs.Main
public import VerifiedLibraries.FrcCli.Proofs.CodecBridge
public import VerifiedLibraries.FrcCli.Proofs.Utf8Pure
public import VerifiedLibraries.FrcCli.Proofs.Utf8
public import VerifiedLibraries.FrcCli.Proofs.Handles
public import VerifiedLibraries.FrcCli.Proofs.CmdPure
public import VerifiedLibraries.FrcCli.Proofs.CmdBuf
public import VerifiedLibraries.FrcCli.Proofs.CmdArgs
public import VerifiedLibraries.FrcCli.Proofs.CmdDispatch
public import VerifiedLibraries.FrcCli.Proofs.Subcmds
public import VerifiedLibraries.FrcCli.Proofs.SubcmdsBridge

/-!
# Verified Bidirectional & Multi-Subcommand C CLI Driver Umbrella (`VerifiedLibraries.FrcCli`)

- **Layer / Role**: Reusable verified C CLI driver, helper library, and hybrid static `musl`
  runtime library (`VerifiedLibraries.FrcCli`, paired with `VerifiedLibraries.Mallocng`).
- **Purpose**:
  1. Re-exports all verified `FrcCli` C driver modules (`frc_streq`, `frc_read_all`,
     `frc_write_all`, `main`), the multi-subcommand router (`frc_cli_run_subcmds` and
     `frc_c_subcmds_stmt` in `Subcmds` / `SubcmdsBridge`), reusable C driver helpers
     (`frc_cmd_dispatch`, typed `frc_cmd_arg_*` extractors, single-call `frc_cmd_resp_*` emitters,
     `struct frc_handles`, and the 9-state RFC 3629 `frc_utf8_*` DFA), hybrid `musl` CRT /
     `__init_libc` / allocator-dependency / stdio transports (`RuntimeDeps`, `ReadWrite`,
     `InitLibc`), the codec adapter contract (`FrcCCodecIface` in `Iface`), and the end-to-end
     whole-binary `Specs.Codec.CodecSpec` bridge (`CodecBridge`).
  2. Verifies `@[fn_spec]` registry completeness across all 89 carved `CodeAtom`s in
     `libfrc_cli_runtime.a` via `#check_fn_specs`.
  3. Provides turnkey whole-binary linking bundles (`FrcCWholeElfPlacement`, `FrcCDriverLoadedCtx`,
     `FrcCSubcmdsWholeElfPlacement`, `FrcCSubcmdsDriverLoadedCtx`, `FrcCDriverWritableInit`,
     `FrcWorldInitOk`) and whole-ELF theorems (`frc_c_decode_stmt`, `frc_c_encode_stmt`,
     `frc_c_codec_stmt`, `frc_c_subcmds_stmt`, `frc_c_subcmds_decode_stmt`,
     `frc_c_subcmds_usage_stmt`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

-- Verify `@[fn_spec]` coverage across all 89 `CodeAtom`s in `libfrc_cli_runtime.a`
-- (`frc_codec` is caller-supplied per codec library; `_start_c` is an internal non-ABI jump target
-- entered solely from `startAtom`).
#check_fn_specs [
  frc_cli_text_s0Atom,
  mainAtom,
  frc_streqAtom,
  frc_read_allAtom,
  frc_write_allAtom,
  startAtom,
  start_cAtom,
  libc_start_main_text_s0Atom,
  initAtom,
  init_sspAtom,
  init_libcAtom,
  libc_start_initAtom,
  libc_start_mainAtom,
  libc_start_main_stage2Atom,
  init_tls_text_s0Atom,
  init_tpAtom,
  copy_tlsAtom,
  init_tlsAtom,
  exit_text_s0Atom,
  funcs_on_exitAtom,
  libc_exit_finiAtom,
  exitAtom,
  exit_exit_text_s0Atom,
  exit_exitAtom,
  set_thread_areaAtom,
  read_text_s0Atom,
  readAtom,
  write_text_s0Atom,
  writeAtom,
  syscall_cp_text_s0Atom,
  syscall_cp_cAtom,
  syscall_cpAtom,
  default_attr_text_s0Atom,
  environ_text_s0Atom,
  defsysinfo_text_s0Atom,
  libc_text_s0Atom,
  errno_location_text_s0Atom,
  errno_locationAtom,
  lock_text_s0Atom,
  lockAtom,
  unlockAtom,
  memcpyAtom,
  memsetAtom,
  memmove_text_s0Atom,
  memmoveAtom,
  mmap_text_s0Atom,
  vm_waitAtom,
  mmapAtom,
  mprotect_text_s0Atom,
  mprotectAtom,
  mremap_text_s0Atom,
  mremap_vm_waitAtom,
  mremapAtom,
  munmap_text_s0Atom,
  munmap_vm_waitAtom,
  munmapAtom,
  syscall_ret_text_s0Atom,
  syscall_retAtom,
  frc_subcmds_text_s0Atom,
  frc_cli_run_subcmdsAtom,
  frc_subcmd_streqAtom,
  frc_subcmd_read_allAtom,
  frc_subcmd_write_allAtom,
  frc_cmd_helpers_text_s0Atom,
  frc_cmd_buf_putAtom,
  frc_cmd_buf_frameAtom,
  frc_cmd_parse_nextAtom,
  frc_cmd_dispatchAtom,
  frc_cmd_arg_i32leAtom,
  frc_cmd_arg_opt_u32leAtom,
  frc_cmd_arg_cstrAtom,
  frc_cmd_resp_emptyAtom,
  frc_cmd_resp_u8Atom,
  frc_cmd_resp_boolAtom,
  frc_cmd_resp_u32leAtom,
  frc_cmd_resp_i32leAtom,
  frc_cmd_resp_opt_u32leAtom,
  frc_cmd_resp_bytesAtom,
  frc_cmd_resp_opt_cstrAtom,
  frc_handles_text_s0Atom,
  frc_handles_initAtom,
  frc_handles_allocAtom,
  frc_handles_getAtom,
  frc_handles_free_slotAtom,
  frc_handles_clear_allAtom,
  frc_utf8_text_s0Atom,
  frc_utf8_stepAtom,
  frc_utf8_validAtom,
  frc_utf8_valid_cstrAtom
] ignoring ["_start_c", "frc_codec"]

end VerifiedLibraries.FrcCli

end
