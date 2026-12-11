// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* 9-state RFC 3629 UTF-8 DFA and NUL-free UTF-8 C-string validator. See `frc_utf8.h`. */

#include "frc_utf8.h"

__attribute__((noinline)) uint8_t frc_utf8_step(uint8_t state, uint8_t b) {
  if (state == 0) {
    if (b <= 0x7fu) return 0;
    if (b >= 0xc2u && b <= 0xdfu) return 1;
    if (b == 0xe0u) return 3;
    if ((b >= 0xe1u && b <= 0xecu) || (b >= 0xeeu && b <= 0xefu)) return 2;
    if (b == 0xedu) return 4;
    if (b == 0xf0u) return 6;
    if (b >= 0xf1u && b <= 0xf3u) return 5;
    if (b == 0xf4u) return 7;
    return 8;
  }
  if (state == 1) return (b >= 0x80u && b <= 0xbfu) ? 0 : 8;
  if (state == 2) return (b >= 0x80u && b <= 0xbfu) ? 1 : 8;
  if (state == 3) return (b >= 0xa0u && b <= 0xbfu) ? 1 : 8;
  if (state == 4) return (b >= 0x80u && b <= 0x9fu) ? 1 : 8;
  if (state == 5) return (b >= 0x80u && b <= 0xbfu) ? 2 : 8;
  if (state == 6) return (b >= 0x90u && b <= 0xbfu) ? 2 : 8;
  if (state == 7) return (b >= 0x80u && b <= 0x8fu) ? 2 : 8;
  return 8;
}

__attribute__((noinline)) int frc_utf8_valid(const unsigned char *buf, size_t len) {
  uint8_t st = FRC_UTF8_ACCEPT;
  for (size_t i = 0; i < len; i++) {
    st = frc_utf8_step(st, buf[i]);
    if (st == FRC_UTF8_REJECT) return 0;
  }
  return st == FRC_UTF8_ACCEPT ? 1 : 0;
}

__attribute__((noinline)) int frc_utf8_valid_cstr(const unsigned char *buf, size_t len) {
  uint8_t st = FRC_UTF8_ACCEPT;
  for (size_t i = 0; i < len; i++) {
    uint8_t b = buf[i];
    if (b == 0) return 0;
    st = frc_utf8_step(st, b);
    if (st == FRC_UTF8_REJECT) return 0;
  }
  return st == FRC_UTF8_ACCEPT ? 1 : 0;
}
