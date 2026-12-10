// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Growable pointer/slot handle table. See `frc_handles.h`. */

#include "frc_handles.h"

#include <stdlib.h>

__attribute__((noinline)) void frc_handles_init(struct frc_handles *h) {
  h->slots = NULL;
  h->len = 0;
  h->cap = 0;
}

__attribute__((noinline)) int frc_handles_alloc(struct frc_handles *h, void *ptr,
                                                uint32_t *out_id) {
  if (ptr == NULL) return 1;
  if (h->len >= 0xffffffffu) return 1;
  if (h->len == h->cap) {
    size_t ncap = h->cap ? h->cap * 2 : 16;
    if (ncap > ((size_t)-1) / sizeof(void *)) return 1;
    void **ns = (void **)realloc(h->slots, ncap * sizeof(void *));
    if (ns == NULL) return 1;
    h->slots = ns;
    h->cap = ncap;
  }
  uint32_t id = (uint32_t)h->len;
  h->slots[h->len] = ptr;
  h->len += 1;
  *out_id = id;
  return 0;
}

__attribute__((noinline)) void *frc_handles_get(const struct frc_handles *h, uint32_t id) {
  if ((size_t)id >= h->len) return NULL;
  return h->slots[id];
}

__attribute__((noinline)) void *frc_handles_free_slot(struct frc_handles *h, uint32_t id) {
  if ((size_t)id >= h->len) return NULL;
  void *old = h->slots[id];
  h->slots[id] = NULL;
  return old;
}

__attribute__((noinline)) void frc_handles_clear_all(struct frc_handles *h, frc_handle_dtor dtor,
                                                     void *ctx) {
  if (dtor != NULL) {
    for (size_t i = 0; i < h->len; i++) {
      void *p = h->slots[i];
      if (p != NULL) {
        h->slots[i] = NULL;
        dtor(p, ctx);
      }
    }
  }
  free(h->slots);
  h->slots = NULL;
  h->len = 0;
  h->cap = 0;
}
