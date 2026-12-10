// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

// Freestanding single-threaded Itanium C++17 ABI runtime for AArch64 static musl
// (`-fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors -faligned-allocation`).
// Zero external header dependencies (uses compiler builtins `__SIZE_TYPE__` and `__UINT64_TYPE__`)
// plus `malloc`, `free`, `aligned_alloc`, and `abort` from `VerifiedLibraries/Mallocng` and
// `VerifiedLibraries/MuslRust`.

using size_t = __SIZE_TYPE__;
using uint8_t = __UINT8_TYPE__;
using uint64_t = __UINT64_TYPE__;

extern "C" {
void *malloc(size_t size);
void free(void *ptr);
void *aligned_alloc(size_t alignment, size_t size);
[[noreturn]] void abort(void);
}

namespace std {
struct nothrow_t {};
enum class align_val_t : size_t {};
}  // namespace std

// ---------------------------------------------------------------------------
// Global allocation operators (`operator new` / `operator new[]`)
// ---------------------------------------------------------------------------

[[gnu::noinline]] void *operator new(size_t size) {
  void *p = malloc(size != 0 ? size : 1);
  if (!p) {
    abort();
  }
  return p;
}

[[gnu::noinline]] void *operator new[](size_t size) {
  return ::operator new(size);
}

[[gnu::noinline]] void *operator new(size_t size, const std::nothrow_t &) noexcept {
  return malloc(size != 0 ? size : 1);
}

[[gnu::noinline]] void *operator new[](size_t size, const std::nothrow_t &) noexcept {
  return malloc(size != 0 ? size : 1);
}

// Musl `mallocng`'s `aligned_alloc(align, req)` accepts any `req >= 1` without requiring
// `req % align == 0` (matching `VerifiedLibraries.Mallocng.alignedAllocNonOomSpec`).
[[gnu::noinline]] void *operator new(size_t size, std::align_val_t al) {
  void *p = aligned_alloc(static_cast<size_t>(al), size != 0 ? size : 1);
  if (!p) {
    abort();
  }
  return p;
}

[[gnu::noinline]] void *operator new[](size_t size, std::align_val_t al) {
  return ::operator new(size, al);
}

[[gnu::noinline]] void *operator new(
    size_t size, std::align_val_t al, const std::nothrow_t &) noexcept {
  return aligned_alloc(static_cast<size_t>(al), size != 0 ? size : 1);
}

[[gnu::noinline]] void *operator new[](
    size_t size, std::align_val_t al, const std::nothrow_t &) noexcept {
  return aligned_alloc(static_cast<size_t>(al), size != 0 ? size : 1);
}

// ---------------------------------------------------------------------------
// Global deallocation operators (`operator delete` / `operator delete[]`)
// ---------------------------------------------------------------------------

[[gnu::noinline]] void operator delete(void *p) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete(void *p, size_t) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete[](void *p) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete[](void *p, size_t) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete(void *p, const std::nothrow_t &) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete[](void *p, const std::nothrow_t &) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete(void *p, std::align_val_t) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete[](void *p, std::align_val_t) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete(void *p, size_t, std::align_val_t) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete[](void *p, size_t, std::align_val_t) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete(
    void *p, std::align_val_t, const std::nothrow_t &) noexcept {
  free(p);
}

[[gnu::noinline]] void operator delete[](
    void *p, std::align_val_t, const std::nothrow_t &) noexcept {
  free(p);
}

// ---------------------------------------------------------------------------
// Itanium C++ ABI & libc++ freestanding hooks
// ---------------------------------------------------------------------------

namespace std {
inline namespace __1 {
[[gnu::noinline, noreturn]] void __libcpp_verbose_abort(char const *, ...) noexcept {
  abort();
}
}  // namespace __1
}  // namespace std

extern "C" {

[[gnu::noinline, noreturn]] void __cxa_pure_virtual(void) {
  abort();
}

// Single-threaded Itanium static-local initialization guards (§3.3.2):
// the first byte of `*guard` is 0 while uninitialized and set to 1 by `__cxa_guard_release`.
[[gnu::noinline]] int __cxa_guard_acquire(uint64_t *guard) {
  const uint8_t *flag = reinterpret_cast<const uint8_t *>(guard);
  return (*flag == 0) ? 1 : 0;
}

[[gnu::noinline]] void __cxa_guard_release(uint64_t *guard) {
  uint8_t *flag = reinterpret_cast<uint8_t *>(guard);
  *flag = 1;
}

[[gnu::noinline]] void __cxa_guard_abort(uint64_t *guard) {
  (void)guard;
}

[[gnu::noinline]] int __cxa_atexit(
    void (*func)(void *), void *arg, void *dso_handle) {
  (void)func;
  (void)arg;
  (void)dso_handle;
  return 0;
}

}  // extern "C"
