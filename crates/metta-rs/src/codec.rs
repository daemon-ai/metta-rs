use crate::error::{MorkError, Result};

/// Owned encoded expression placeholder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedExpr(Vec<u8>);

impl EncodedExpr {
    /// Construct an encoded expression from already validated bytes.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// Borrow the encoded bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// Report that the real Hyperon atom codec is not implemented yet.
pub fn encode_atom_placeholder() -> Result<EncodedExpr> {
    Err(MorkError::Unimplemented("Hyperon atom encoding"))
}
