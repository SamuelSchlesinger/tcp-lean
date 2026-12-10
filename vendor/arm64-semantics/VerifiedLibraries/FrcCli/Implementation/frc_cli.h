// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Shared C driver for the Formal RFC command-line contract (`Specs/Codec/Cli.lean`).
 *
 * An RFC's C CLI is `frc_cli.c` + one glue file defining `frc_codec`, `frc_max_in`, and
 * `frc_max_out`, linked statically against `musl` (`mallocng`). The driver:
 *   - selects the mode from `argv[1]` (`"decode"` or `"encode"`); any other argv exits 64
 *     (`FRC_USAGE`);
 *   - reads `stdin` up to `frc_max_in` bytes into a growing `malloc` buffer, exiting 2
 *     (`FRC_STDIN_TOO_LONG`) if `stdin` exceeds `frc_max_in`;
 *   - calls the codec once on the whole input with output cap `frc_max_out`;
 *   - on success writes the output to `stdout` and exits 0; on rejection exits 1 (`FRC_REJECT`).
 * Out-of-memory in the driver also exits 1 (never `abort`). */

#ifndef FRC_CLI_H
#define FRC_CLI_H

#include <stddef.h>

#define FRC_OK 0
#define FRC_REJECT 1
#define FRC_STDIN_TOO_LONG 2
#define FRC_USAGE 64

enum frc_mode { FRC_DECODE = 0, FRC_ENCODE = 1 };

/* Run the codec in `mode` on `in[0..in_len)`. On success store a `malloc`ed buffer in `*out` and
 * its length (at most `max_out`) in `*out_len` and return `FRC_OK`. Otherwise return `FRC_REJECT`
 * (`*out` untouched or freed). Implemented once per RFC implementation. */
int frc_codec(int mode, const unsigned char *in, size_t in_len, size_t max_out,
              unsigned char **out, size_t *out_len);

/* Input cap enforced by `frc_read_all` (`Budget.maxIn`), defined once per RFC implementation. */
extern const size_t frc_max_in;

/* Output cap passed to `frc_codec` (`Budget.maxOut`), defined once per RFC implementation. */
extern const size_t frc_max_out;

/* ---------- multi-subcommand CLI router (`frc_subcmds.c`) ---------- */

/* Single-subcommand handler: runs on `in[0..in_len)` with output cap `max_out`. On success stores
 * a `malloc`ed buffer (or `NULL` when `*out_len == 0`) in `*out` and its length (at most
 * `max_out`) in `*out_len`, returning `FRC_OK`. Otherwise returns `FRC_REJECT`. */
typedef int (*frc_codec_fn)(const unsigned char *in, size_t in_len, size_t max_out,
                            unsigned char **out, size_t *out_len);

/* One entry in a multi-subcommand dispatch table (`argv[1]` -> `fn`). */
struct frc_subcmd {
  const char *name;
  frc_codec_fn fn;
};

/* Route `argv[1]` against `cmds[0..n_cmds)` (returning `FRC_USAGE` on `argc != 2` or mismatch),
 * read `stdin` up to `max_in`, invoke the matched `fn`, write `stdout`, and return the matching
 * `FRC_*` status code. */
int frc_cli_run_subcmds(int argc, char **argv, const struct frc_subcmd *cmds, size_t n_cmds,
                        size_t max_in, size_t max_out);

#endif
