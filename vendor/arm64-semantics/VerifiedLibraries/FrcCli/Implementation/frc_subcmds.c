// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Multi-subcommand C CLI router (`frc_cli_run_subcmds`). Self-contained translation unit so
 * multi-subcommand binaries can define their own `main` calling `frc_cli_run_subcmds` without
 * pulling in `frc_cli.o`'s `main`, while keeping `frc_cli.o` byte-for-byte unchanged. */

#include "frc_cli.h"

#include <stdlib.h>
#include <unistd.h>

__attribute__((noinline)) static int frc_subcmd_streq(const char *a, const char *b) {
  while (*a != 0 && *a == *b) {
    a++;
    b++;
  }
  return *a == *b;
}

/* Read all of fd 0 up to `max_in` bytes. Identical to `frc_read_all` in `frc_cli.c`. */
__attribute__((noinline)) static int frc_subcmd_read_all(unsigned char **buf, size_t *len,
                                                         size_t max_in) {
  size_t cap = 4096, n = 0;
  unsigned char *b = malloc(cap);
  if (b == NULL) return FRC_REJECT;
  for (;;) {
    if (n > max_in) {
      free(b);
      return FRC_STDIN_TOO_LONG;
    }
    if (n == cap) {
      size_t ncap = cap * 2;
      unsigned char *nb = realloc(b, ncap);
      if (nb == NULL) {
        free(b);
        return FRC_REJECT;
      }
      b = nb;
      cap = ncap;
    }
    ssize_t r = read(0, b + n, cap - n);
    if (r < 0) {
      free(b);
      return FRC_REJECT;
    }
    if (r == 0) break;
    n += (size_t)r;
  }
  *buf = b;
  *len = n;
  return FRC_OK;
}

/* Write all of `buf[0..len)` to fd 1. Identical to `frc_write_all` in `frc_cli.c`. */
__attribute__((noinline)) static int frc_subcmd_write_all(const unsigned char *buf, size_t len) {
  while (len > 0) {
    ssize_t w = write(1, buf, len);
    if (w <= 0) return 1;
    buf += w;
    len -= (size_t)w;
  }
  return 0;
}

__attribute__((noinline)) int frc_cli_run_subcmds(int argc, char **argv,
                                                  const struct frc_subcmd *cmds, size_t n_cmds,
                                                  size_t max_in, size_t max_out) {
  if (argc != 2) return FRC_USAGE;
  frc_codec_fn fn = NULL;
  for (size_t i = 0; i < n_cmds; i++) {
    if (frc_subcmd_streq(argv[1], cmds[i].name)) {
      fn = cmds[i].fn;
      break;
    }
  }
  if (fn == NULL) return FRC_USAGE;
  unsigned char *in = NULL, *out = NULL;
  size_t in_len = 0, out_len = 0;
  int rrc = frc_subcmd_read_all(&in, &in_len, max_in);
  if (rrc != FRC_OK) return rrc;
  int rc = fn(in, in_len, max_out, &out, &out_len);
  free(in);
  if (rc != FRC_OK || out_len > max_out) return FRC_REJECT;
  if (frc_subcmd_write_all(out, out_len) != 0) return FRC_REJECT;
  free(out);
  return FRC_OK;
}
