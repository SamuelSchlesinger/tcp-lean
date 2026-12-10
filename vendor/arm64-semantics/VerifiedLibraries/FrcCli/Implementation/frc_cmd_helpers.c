// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Table-driven command-script dispatcher, typed argument extractors, and single-call response
 * emitters. See `frc_cmd_helpers.h`. */

#include "frc_cmd_helpers.h"

#include <stdlib.h>
#include <string.h>

__attribute__((noinline)) int frc_cmd_buf_put(struct frc_buf *b, const unsigned char *src,
                                              size_t k, size_t max) {
  if (k > max || b->len > max - k) return 1;
  if (b->len + k > b->cap) {
    size_t ncap = b->cap ? b->cap : 64;
    while (ncap < b->len + k) {
      if (ncap > ((size_t)-1) / 2) return 1;
      ncap *= 2;
    }
    unsigned char *nd = (unsigned char *)realloc(b->data, ncap);
    if (nd == NULL) return 1;
    b->data = nd;
    b->cap = ncap;
  }
  if (k > 0) memcpy(b->data + b->len, src, k);
  b->len += k;
  return 0;
}

__attribute__((noinline)) int frc_cmd_buf_frame(struct frc_buf *b, const unsigned char *resp,
                                                size_t k, size_t max) {
  if (k > 0xffffffffu) return 1;
  if (4 > max || k > max - 4 || b->len > max - 4 - k) return 1;
  unsigned char hdr[4] = {
      (unsigned char)k,
      (unsigned char)(k >> 8),
      (unsigned char)(k >> 16),
      (unsigned char)(k >> 24),
  };
  if (frc_cmd_buf_put(b, hdr, 4, max) != 0) return 1;
  return frc_cmd_buf_put(b, resp, k, max);
}

__attribute__((noinline)) int frc_cmd_parse_next(struct frc_cmd_reader *rd, struct frc_cmd *c) {
  if (rd->n < 2) return 1;
  c->op = rd->p[0];
  c->nargs = rd->p[1];
  rd->p += 2;
  rd->n -= 2;
  for (unsigned i = 0; i < c->nargs; i++) {
    if (rd->n < 4) return 1;
    size_t l = (size_t)rd->p[0] | ((size_t)rd->p[1] << 8) | ((size_t)rd->p[2] << 16) |
               ((size_t)rd->p[3] << 24);
    rd->p += 4;
    rd->n -= 4;
    if (l > rd->n) return 1;
    c->arg[i] = rd->p;
    c->len[i] = l;
    rd->p += l;
    rd->n -= l;
  }
  return 0;
}

__attribute__((noinline)) int frc_cmd_dispatch(const unsigned char *in, size_t in_len,
                                               size_t max_out, const struct frc_cmd_op *ops,
                                               size_t n_ops, void *ctx, unsigned char **out,
                                               size_t *out_len) {
  if (in_len < 4) return FRC_REJECT;
  uint32_t n_cmds = (uint32_t)in[0] | ((uint32_t)in[1] << 8) | ((uint32_t)in[2] << 16) |
                    ((uint32_t)in[3] << 24);
  struct frc_cmd_reader rd;
  rd.p = in + 4;
  rd.n = in_len - 4;
  struct frc_buf buf;
  buf.data = NULL;
  buf.len = 0;
  buf.cap = 0;
  struct frc_cmd cmd;
  for (uint32_t k = 0; k < n_cmds; k++) {
    if (frc_cmd_parse_next(&rd, &cmd) != 0) {
      free(buf.data);
      return FRC_REJECT;
    }
    const struct frc_cmd_op *entry = NULL;
    for (size_t j = 0; j < n_ops; j++) {
      if ((unsigned)ops[j].op == cmd.op) {
        entry = &ops[j];
        break;
      }
    }
    if (entry == NULL || cmd.nargs < (unsigned)entry->min_args ||
        cmd.nargs > (unsigned)entry->max_args || entry->handler == NULL) {
      free(buf.data);
      return FRC_REJECT;
    }
    if (entry->handler(ctx, &cmd, &buf, max_out) != FRC_OK) {
      free(buf.data);
      return FRC_REJECT;
    }
  }
  if (rd.n != 0) {
    free(buf.data);
    return FRC_REJECT;
  }
  *out = buf.data;
  *out_len = buf.len;
  return FRC_OK;
}

__attribute__((noinline)) int frc_cmd_arg_i32le(const struct frc_cmd *c, unsigned i, int32_t *out) {
  if (i >= c->nargs || c->len[i] != 4) return 1;
  const unsigned char *p = c->arg[i];
  uint32_t u = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) |
               ((uint32_t)p[3] << 24);
  *out = (int32_t)u;
  return 0;
}

__attribute__((noinline)) int frc_cmd_arg_opt_u32le(const struct frc_cmd *c, unsigned i,
                                                    int *is_some, uint32_t *out) {
  if (i >= c->nargs) return 1;
  size_t l = c->len[i];
  const unsigned char *p = c->arg[i];
  if (l == 1 && p[0] == 0) {
    *is_some = 0;
    *out = 0;
    return 0;
  }
  if (l == 5 && p[0] == 1) {
    *is_some = 1;
    *out = (uint32_t)p[1] | ((uint32_t)p[2] << 8) | ((uint32_t)p[3] << 16) |
           ((uint32_t)p[4] << 24);
    return 0;
  }
  return 1;
}

__attribute__((noinline)) int frc_cmd_arg_cstr(const struct frc_cmd *c, unsigned i, char **out,
                                               size_t *out_len) {
  if (i >= c->nargs) return 1;
  size_t l = c->len[i];
  const unsigned char *p = c->arg[i];
  for (size_t j = 0; j < l; j++) {
    if (p[j] == 0) return 1;
  }
  if (l == (size_t)-1) return 1;
  char *s = (char *)malloc(l + 1);
  if (s == NULL) return 1;
  if (l > 0) memcpy(s, p, l);
  s[l] = '\0';
  *out = s;
  if (out_len != NULL) *out_len = l;
  return 0;
}

__attribute__((noinline)) int frc_cmd_resp_empty(struct frc_buf *out, size_t max_out) {
  return frc_cmd_buf_frame(out, NULL, 0, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_u8(struct frc_buf *out, uint8_t v, size_t max_out) {
  unsigned char b[1] = {v};
  return frc_cmd_buf_frame(out, b, 1, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_bool(struct frc_buf *out, int v, size_t max_out) {
  unsigned char b[1] = {v ? 1u : 0u};
  return frc_cmd_buf_frame(out, b, 1, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_u32le(struct frc_buf *out, uint32_t v, size_t max_out) {
  unsigned char b[4] = {
      (unsigned char)v,
      (unsigned char)(v >> 8),
      (unsigned char)(v >> 16),
      (unsigned char)(v >> 24),
  };
  return frc_cmd_buf_frame(out, b, 4, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_i32le(struct frc_buf *out, int32_t v, size_t max_out) {
  uint32_t u = (uint32_t)v;
  unsigned char b[4] = {
      (unsigned char)u,
      (unsigned char)(u >> 8),
      (unsigned char)(u >> 16),
      (unsigned char)(u >> 24),
  };
  return frc_cmd_buf_frame(out, b, 4, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_opt_u32le(struct frc_buf *out, int is_some, uint32_t v,
                                                     size_t max_out) {
  if (!is_some) {
    unsigned char z[1] = {0};
    return frc_cmd_buf_frame(out, z, 1, max_out);
  }
  unsigned char b[5] = {
      1,
      (unsigned char)v,
      (unsigned char)(v >> 8),
      (unsigned char)(v >> 16),
      (unsigned char)(v >> 24),
  };
  return frc_cmd_buf_frame(out, b, 5, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_bytes(struct frc_buf *out, const unsigned char *p,
                                                 size_t len, size_t max_out) {
  return frc_cmd_buf_frame(out, p, len, max_out);
}

__attribute__((noinline)) int frc_cmd_resp_opt_cstr(struct frc_buf *out, const char *s,
                                                    size_t max_out) {
  if (s == NULL) {
    unsigned char z[1] = {0};
    return frc_cmd_buf_frame(out, z, 1, max_out);
  }
  size_t n = 0;
  while (s[n] != '\0') n++;
  if (n >= 0xffffffffu) return 1;
  if (5 > max_out || n > max_out - 5 || out->len > max_out - 5 - n) return 1;
  size_t flen = 1 + n;
  unsigned char hdr[5] = {
      (unsigned char)flen,
      (unsigned char)(flen >> 8),
      (unsigned char)(flen >> 16),
      (unsigned char)(flen >> 24),
      1,
  };
  if (frc_cmd_buf_put(out, hdr, 5, max_out) != 0) return 1;
  return frc_cmd_buf_put(out, (const unsigned char *)s, n, max_out);
}
