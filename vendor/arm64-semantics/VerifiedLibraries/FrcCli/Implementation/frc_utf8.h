// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* 9-state RFC 3629 UTF-8 DFA and NUL-free UTF-8 C-string validator. */

#ifndef FRC_UTF8_H
#define FRC_UTF8_H

#include <stddef.h>
#include <stdint.h>

/* Ground accepting state (ready for the next Unicode scalar value). */
#define FRC_UTF8_ACCEPT 0u

/* Absorbing error state (ill-formed byte sequence). */
#define FRC_UTF8_REJECT 8u

/* Advance the 9-state RFC 3629 UTF-8 DFA (`0..8`) by one byte `b`. Any state `>= 8` remains in
 * `FRC_UTF8_REJECT` (`8`). */
uint8_t frc_utf8_step(uint8_t state, uint8_t b);

/* Return 1 iff `buf[0..len)` is valid RFC 3629 UTF-8, else 0. */
int frc_utf8_valid(const unsigned char *buf, size_t len);

/* Return 1 iff `buf[0..len)` is valid RFC 3629 UTF-8 and contains no NUL (`0x00`) bytes, else 0. */
int frc_utf8_valid_cstr(const unsigned char *buf, size_t len);

#endif
