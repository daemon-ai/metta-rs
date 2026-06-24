//! Rust integration layer for running MeTTa over MORK.
//!
//! This crate starts as scaffold: the public module layout matches the
//! integration design, while concrete `Space` and reducer implementations land in
//! later PRs.

pub mod bindings;
pub mod codec;
pub mod error;
pub mod query;
pub mod reducer;
pub mod space;
pub mod store;

pub use error::{MorkError, Result};
pub use space::MorkSpace;
pub use store::MorkStore;

/// Version of the scaffolded adapter API.
pub const ADAPTER_API_VERSION: &str = env!("CARGO_PKG_VERSION");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exposes_adapter_version() {
        assert_eq!(ADAPTER_API_VERSION, "0.1.0");
    }
}
