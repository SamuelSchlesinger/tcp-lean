// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Growable pointer/slot handle table with monotonic non-reused `uint32_t` handle IDs. */

#ifndef FRC_HANDLES_H
#define FRC_HANDLES_H

#include <stddef.h>
#include <stdint.h>

/* Growable array of opaque pointers (`NULL` denotes a freed/empty slot). */
struct frc_handles {
  void **slots;
  size_t len;
  size_t cap;
};

/* Destructor callback invoked on each live slot during `frc_handles_clear_all`. */
typedef void (*frc_handle_dtor)(void *ptr, void *ctx);

/* Initialize `*h` to the empty table `{NULL, 0, 0}`. */
void frc_handles_init(struct frc_handles *h);

/* Append non-null `ptr` into a fresh handle slot and write its `uint32_t` ID into `*out_id`.
 * Returns 0 on success, 1 on `ptr == NULL`, ID/capacity overflow, or OOM. */
int frc_handles_alloc(struct frc_handles *h, void *ptr, uint32_t *out_id);

/* Return the pointer stored at slot `id`, or `NULL` if `id >= h->len` or the slot was freed. */
void *frc_handles_get(const struct frc_handles *h, uint32_t id);

/* Clear slot `id` to `NULL` and return its previous pointer (or `NULL` if out-of-range/empty). */
void *frc_handles_free_slot(struct frc_handles *h, uint32_t id);

/* For each live slot `i` (`h->slots[i] != NULL`), clear `h->slots[i] = NULL` and invoke
 * `dtor(ptr, ctx)` when `dtor != NULL`, then free `h->slots` and reset `*h` to `{NULL, 0, 0}`. */
void frc_handles_clear_all(struct frc_handles *h, frc_handle_dtor dtor, void *ctx);

#endif
