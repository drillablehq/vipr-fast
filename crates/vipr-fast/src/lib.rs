pub mod checker;
pub mod parser;
pub mod rat;

use std::fs::File;
use std::path::Path;

use memmap2::Mmap;

pub use checker::{CheckStats, verify_certificate, verify_certificate_with_pool};
pub use parser::{
    Certificate, parse_certificate, parse_certificate_with_pool, parse_certificate_with_threads,
};

/// End-to-end zero-copy `mmap` parse + exact 3-tier verification of a `.vipr` file.
pub fn check_vipr_file(path: &Path, num_threads: usize) -> Result<CheckStats, String> {
    let file = File::open(path).map_err(|e| format!("cannot open {}: {e}", path.display()))?;
    // SAFETY: Read-only mapping of an immutable certificate file for the duration of parsing.
    let mmap = unsafe { Mmap::map(&file) }
        .map_err(|e| format!("mmap failed for {}: {e}", path.display()))?;

    let pool = if num_threads > 1 {
        Some(
            rayon::ThreadPoolBuilder::new()
                .num_threads(num_threads)
                .build()
                .map_err(|e| format!("failed to build thread pool: {e}"))?,
        )
    } else {
        None
    };

    let cert = parse_certificate_with_pool(&mmap, pool.as_ref())?;
    // Unmap the certificate file before verification so its pages do not sit resident alongside scratch buffers.
    drop(mmap);
    verify_certificate_with_pool(&cert, pool.as_ref())
}
