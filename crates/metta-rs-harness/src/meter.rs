//! Memory measurement: a counting global allocator plus a peak-RSS probe, used
//! to report bytes-per-atom for each backend. This is what makes the memory/scale
//! win (or lack of one) observable rather than asserted.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

static ALLOCATED: AtomicUsize = AtomicUsize::new(0);
static DEALLOCATED: AtomicUsize = AtomicUsize::new(0);
static PEAK_LIVE: AtomicUsize = AtomicUsize::new(0);

/// A `System`-wrapping allocator that tracks live bytes and a peak watermark.
/// Overhead is two relaxed atomics per (de)allocation.
pub struct CountingAlloc;

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = System.alloc(layout);
        if !ptr.is_null() {
            let allocated = ALLOCATED.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            let live = allocated.saturating_sub(DEALLOCATED.load(Ordering::Relaxed));
            PEAK_LIVE.fetch_max(live, Ordering::Relaxed);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout);
        DEALLOCATED.fetch_add(layout.size(), Ordering::Relaxed);
    }
}

/// Currently live bytes (allocated minus deallocated).
pub fn live_bytes() -> usize {
    ALLOCATED
        .load(Ordering::Relaxed)
        .saturating_sub(DEALLOCATED.load(Ordering::Relaxed))
}

/// Reset the peak-live watermark to the current live byte count.
pub fn reset_peak() {
    PEAK_LIVE.store(live_bytes(), Ordering::Relaxed);
}

/// The peak live byte count observed since the last [`reset_peak`].
pub fn peak_live_bytes() -> usize {
    PEAK_LIVE.load(Ordering::Relaxed)
}

/// Process peak resident set size in kB (Linux `VmHWM`), if available.
pub fn peak_rss_kb() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.split_whitespace().next()?.parse().ok();
        }
    }
    None
}
