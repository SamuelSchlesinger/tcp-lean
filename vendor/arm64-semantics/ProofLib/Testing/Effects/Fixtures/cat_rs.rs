// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Minimal AArch64 Linux `cat` in Rust: alternates 64-byte `read`/`write` syscalls
//! using a static `.bss` 64-byte buffer (deliberately placed at a different physical
//! address from C's stack buffer) with matching 64-byte read chunk size until EOF.

#![no_std]
#![no_main]

use core::arch::asm;
use core::panic::PanicInfo;

static mut BUF: [u8; 64] = [0u8; 64];

#[inline(always)]
unsafe fn sys_read(fd: usize, buf: *mut u8, count: usize) -> isize {
    let ret: isize;
    asm!(
        "svc #0",
        in("x8") 63usize,
        inout("x0") fd => ret,
        in("x1") buf,
        in("x2") count,
        options(nostack),
    );
    ret
}

#[inline(always)]
unsafe fn sys_write(fd: usize, buf: *const u8, count: usize) -> isize {
    let ret: isize;
    asm!(
        "svc #0",
        in("x8") 64usize,
        inout("x0") fd => ret,
        in("x1") buf,
        in("x2") count,
        options(nostack),
    );
    ret
}

#[inline(always)]
unsafe fn sys_exit_group(code: usize) -> ! {
    asm!(
        "svc #0",
        in("x8") 94usize,
        in("x0") code,
        options(noreturn, nostack),
    );
}

#[no_mangle]
pub unsafe extern "C" fn _start() -> ! {
    let ptr = core::ptr::addr_of_mut!(BUF) as *mut u8;
    loop {
        let n = sys_read(0, ptr, 64);
        if n <= 0 {
            sys_exit_group(if n == 0 { 0 } else { 1 });
        }
        let mut off: isize = 0;
        while off < n {
            let w = sys_write(1, ptr.offset(off), (n - off) as usize);
            if w <= 0 {
                sys_exit_group(1);
            }
            off += w;
        }
    }
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    unsafe { sys_exit_group(1) }
}
