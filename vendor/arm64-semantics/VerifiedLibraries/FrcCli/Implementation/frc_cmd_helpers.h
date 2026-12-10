// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Table-driven command-script dispatcher, typed argument extractors, and single-call framed
 * response emitters for C API-script CLI drivers (`Specs/Codec/CmdCli.lean`). */

#ifndef FRC_CMD_HELPERS_H
#define FRC_CMD_HELPERS_H

#include "frc_cli.h"

#include <stddef.h>
#include <stdint.h>

#ifndef FRC_BUF_DEFINED
#define FRC_BUF_DEFINED
/* Growing output buffer (`malloc`ed `data`, or `NULL` when `cap == 0`). */
struct frc_buf {
  unsigned char *data;
  size_t len;
  size_t cap;
};
#endif

#ifndef FRC_CMD_TYPES_DEFINED
#define FRC_CMD_TYPES_DEFINED
/* Zero-copy command-script input cursor. */
struct frc_cmd_reader {
  const unsigned char *p;
  size_t n;
};

/* One parsed command (`op:u8, nargs:u8, nargs x (len:u32le, bytes)`). */
struct frc_cmd {
  unsigned op;
  unsigned nargs;
  const unsigned char *arg[255];
  size_t len[255];
};
#endif

/* Command handler invoked by `frc_cmd_dispatch`. Returns `FRC_OK` (0) on success or non-zero on
 * rejection. */
typedef int (*frc_cmd_handler_fn)(void *ctx, const struct frc_cmd *cmd, struct frc_buf *out,
                                  size_t max_out);

/* One row in a `frc_cmd_dispatch` opcode table. */
struct frc_cmd_op {
  uint8_t op;
  uint8_t min_args;
  uint8_t max_args;
  frc_cmd_handler_fn handler;
};

/* Append `src[0..k)` to `b`, keeping `b->len <= max`. Returns 0 on success, 1 on cap or OOM. */
int frc_cmd_buf_put(struct frc_buf *b, const unsigned char *src, size_t k, size_t max);

/* Append `len:u32le || resp[0..k)` to `b`, keeping `b->len <= max`. Atomic on cap overflow. */
int frc_cmd_buf_frame(struct frc_buf *b, const unsigned char *resp, size_t k, size_t max);

/* Parse one command (`op:u8, nargs:u8, nargs x (len:u32le, bytes)`) from `rd` into `c`.
 * Returns 0 on success, 1 on truncated input. */
int frc_cmd_parse_next(struct frc_cmd_reader *rd, struct frc_cmd *c);

/* Parse a `[n_cmds: u32le]`-prefixed script, dispatch each command via `ops[0..n_ops)` checking
 * `min_args <= cmd.nargs <= max_args`, reject trailing bytes, and return the framed output buffer
 * in `*out` / `*out_len`. Returns `FRC_OK` (0) or `FRC_REJECT` (1). */
int frc_cmd_dispatch(const unsigned char *in, size_t in_len, size_t max_out,
                     const struct frc_cmd_op *ops, size_t n_ops, void *ctx, unsigned char **out,
                     size_t *out_len);

/* ---------- typed command-argument extractors (`0` on success, `1` on reject) ---------- */

/* Extract 4-byte little-endian signed `int32_t` argument `i` into `*out`. */
int frc_cmd_arg_i32le(const struct frc_cmd *c, unsigned i, int32_t *out);

/* Extract tagged optional `u32le` argument `i`: `[0]` -> `*is_some = 0, *out = 0`;
 * `[1, b0, b1, b2, b3]` -> `*is_some = 1, *out = u32le(b0..b3)`. */
int frc_cmd_arg_opt_u32le(const struct frc_cmd *c, unsigned i, int *is_some, uint32_t *out);

/* Extract NUL-free argument `i` as a newly `malloc`ed NUL-terminated C string in `*out` (and its
 * byte length in `*out_len` when `out_len != NULL`). Caller frees `*out`. */
int frc_cmd_arg_cstr(const struct frc_cmd *c, unsigned i, char **out, size_t *out_len);

/* ---------- single-call framed response emitters (`0` on success, `1` on cap/OOM) ---------- */

/* Emit empty response frame `u32le(0)`. */
int frc_cmd_resp_empty(struct frc_buf *out, size_t max_out);

/* Emit 1-byte `uint8_t` response frame `u32le(1) || [v]`. */
int frc_cmd_resp_u8(struct frc_buf *out, uint8_t v, size_t max_out);

/* Emit 1-byte boolean response frame `u32le(1) || [v ? 1 : 0]`. */
int frc_cmd_resp_bool(struct frc_buf *out, int v, size_t max_out);

/* Emit 4-byte `u32le` response frame `u32le(4) || u32le(v)`. */
int frc_cmd_resp_u32le(struct frc_buf *out, uint32_t v, size_t max_out);

/* Emit 4-byte `i32le` response frame `u32le(4) || u32le((uint32_t)v)`. */
int frc_cmd_resp_i32le(struct frc_buf *out, int32_t v, size_t max_out);

/* Emit tagged optional `u32le` response frame: `frame([0])` or `frame([1] || u32le(v))`. */
int frc_cmd_resp_opt_u32le(struct frc_buf *out, int is_some, uint32_t v, size_t max_out);

/* Emit raw byte-slice response frame `u32le(len) || p[0..len)`. */
int frc_cmd_resp_bytes(struct frc_buf *out, const unsigned char *p, size_t len, size_t max_out);

/* Emit tagged optional NUL-terminated C-string response frame: `frame([0])` if `s == NULL`, else
 * `frame([1] || s[0..strlen(s)))`. */
int frc_cmd_resp_opt_cstr(struct frc_buf *out, const char *s, size_t max_out);

#endif
