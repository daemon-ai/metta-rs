use std::fmt;

/// Crate-local result type.
pub type Result<T> = std::result::Result<T, MorkError>;

/// Errors returned by the MORK-backed adapter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MorkError {
    /// The requested operation has not been implemented in the scaffold yet.
    Unimplemented(&'static str),
    /// An atom cannot be represented by MORK's current compact encoding.
    UnsupportedEncoding { reason: String },
}

impl fmt::Display for MorkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unimplemented(operation) => write!(f, "{operation} is not implemented yet"),
            Self::UnsupportedEncoding { reason } => write!(f, "unsupported encoding: {reason}"),
        }
    }
}

impl std::error::Error for MorkError {}
