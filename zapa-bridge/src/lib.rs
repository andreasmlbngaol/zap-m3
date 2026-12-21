//! Thin C-ABI shared-library wrapper exposing `zapfast::bridge` to ZapA (Compose Desktop).

use std::ffi::c_char;

use zapfast::bridge::ZapaEngine;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_create(
    config_json: *const c_char,
    err_out: *mut *mut c_char,
) -> *mut ZapaEngine {
    unsafe { zapfast::bridge::c_create(config_json, err_out) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_command(
    engine: *mut ZapaEngine,
    cmd_json: *const c_char,
) -> *mut c_char {
    unsafe { zapfast::bridge::c_command(engine, cmd_json) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_snapshot(engine: *mut ZapaEngine) -> *mut c_char {
    unsafe { zapfast::bridge::c_snapshot(engine) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_wait_wake(engine: *mut ZapaEngine, timeout_ms: u32) -> u64 {
    unsafe { zapfast::bridge::c_wait_wake(engine, timeout_ms) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_copy_frame(
    engine: *mut ZapaEngine,
    kind: *const c_char,
    out_width: *mut u32,
    out_height: *mut u32,
    out_buf: *mut u8,
    buf_cap: usize,
) -> usize {
    unsafe { zapfast::bridge::c_copy_frame(engine, kind, out_width, out_height, out_buf, buf_cap) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_free_string(ptr: *mut c_char) {
    unsafe { zapfast::bridge::c_free_string(ptr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zapa_destroy(engine: *mut ZapaEngine) {
    unsafe { zapfast::bridge::c_destroy(engine) }
}
