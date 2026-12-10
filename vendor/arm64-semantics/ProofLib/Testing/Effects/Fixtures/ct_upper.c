// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/*
 * Copyright 2026 Google LLC
 *
 * All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
 * limitations under the License.
 */

/* Minimal AArch64 Linux branchless constant-time ASCII uppercase filter in C.
 * Enables Armv8.4-A Data Independent Timing (`MSR DIT, #1`), reads stdin in 64-byte chunks,
 * performs exactly 1 byte load + 1 byte store per input byte with zero secret-dependent branches
 * or memory addresses, and writes to stdout. */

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
    /* Enable Armv8.4-A Data Independent Timing (`MSR DIT, #1`, encoding 0xd503415f)
     * before reading or processing any secret input bytes. */
    __asm__ volatile(".inst 0xd503415f" : : : "memory");
    unsigned char buf[64];
    for (;;) {
        long n = sys_read(0, buf, sizeof(buf));
        if (n <= 0) {
            sys_exit_group(n == 0 ? 0 : 1);
        }
        for (long i = 0; i < n; i++) {
            unsigned char b = buf[i];
            unsigned char delta = (unsigned char)(b - 0x61);
            unsigned char upper = (unsigned char)(b - 0x20);
            buf[i] = (delta < 26) ? upper : b;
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
