// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/* Minimal AArch64 Linux `cat` in C: alternates 64-byte `read`/`write` syscalls
 * using a stack-allocated 64-byte buffer until EOF. */

static inline long sys_read(int fd, void *buf, unsigned long count) {
    register long x0 __asm__("x0") = fd;
    register long x1 __asm__("x1") = (long)buf;
    register long x2 __asm__("x2") = (long)count;
    register long x8 __asm__("x8") = 63; /* __NR_read */
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x8)
                     : "memory");
    return x0;
}

static inline long sys_write(int fd, const void *buf, unsigned long count) {
    register long x0 __asm__("x0") = fd;
    register long x1 __asm__("x1") = (long)buf;
    register long x2 __asm__("x2") = (long)count;
    register long x8 __asm__("x8") = 64; /* __NR_write */
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x8)
                     : "memory");
    return x0;
}

__attribute__((noreturn))
static inline void sys_exit_group(long code) {
    register long x0 __asm__("x0") = code;
    register long x8 __asm__("x8") = 94; /* __NR_exit_group */
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8) : "memory");
    __builtin_unreachable();
}

__attribute__((noreturn))
void _start(void) {
    unsigned char buf[64];
    for (;;) {
        long n = sys_read(0, buf, sizeof(buf));
        if (n <= 0) {
            sys_exit_group(n == 0 ? 0 : 1);
        }
        long off = 0;
        while (off < n) {
            long w = sys_write(1, buf + off, (unsigned long)(n - off));
            if (w <= 0) {
                sys_exit_group(1);
            }
            off += w;
        }
    }
}
