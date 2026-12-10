// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

// mprotect(2) PROT_READ|PROT_EXEC on executable text pages: succeeds idempotently, preserves
// readable/executable code bytes, handles len == 0 / unaligned addr -> EINVAL / unmapped -> ENOMEM.
#include "sd_rt.h"

#define MM_RX (PROT_READ | PROT_EXEC)

static inline i64 mm_mprotect(u64 a, u64 l, u64 prot) { return sd_sys3(SYS_mprotect, a, l, prot); }

int sd_main(int argc, char **argv) {
  (void)argc;
  (void)argv;
  u64 fn_addr = (u64)&sd_main;
  u64 text_page = fn_addr & ~(PAGE - 1);
  u8 first_before = *(volatile const u8 *)fn_addr;
  SD_EXPECT("mprotect_rx_unaligned", mm_mprotect(text_page + 8, PAGE, MM_RX), -EINVAL);
  SD_EXPECT("mprotect_rx_len0", mm_mprotect(text_page, 0, MM_RX), 0);
  SD_EXPECT("mprotect_rx_text", mm_mprotect(text_page, 123, MM_RX), 0);
  u8 first_after = *(volatile const u8 *)fn_addr;
  SD_CHECK("text_byte_kept", first_before == first_after);
  SD_EXPECT("mprotect_rx_unmapped", mm_mprotect(0x20000000ULL, PAGE, MM_RX), -ENOMEM);
  return 0;
}
