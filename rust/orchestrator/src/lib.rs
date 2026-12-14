//! ATHANOR — Autonomous Scientific Discovery Engine (orchestrator library).
//!
//! Trust boundary: this crate *proposes*, *computes*, *searches* and
//! *organises*. It never certifies. Certification is performed exclusively by
//! the Lean kernel through [`lean::Verifier`], and the resulting verdicts are
//! recorded with the exact source that was checked.

pub mod archimedes;
pub mod bench;
pub mod conjecture;
pub mod daedalus;
pub mod eris;
pub mod formula;
pub mod graphs;
pub mod hermes;
pub mod janus;
pub mod json;
pub mod lean;
pub mod model;
pub mod pipeline;
pub mod research;
pub mod sequences;
pub mod store;

/// Version of the orchestrator, used in provenance records.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// FNV-1a 64-bit hash. Used only to label artifacts for change detection; it
/// is explicitly **not** a cryptographic digest and is labelled as such in
/// every record that contains it.
pub fn artifact_hash(bytes: &[u8]) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        hash ^= *b as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("fnv1a64:{hash:016x}")
}
