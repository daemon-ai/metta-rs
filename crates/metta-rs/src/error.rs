use std::fmt;

/// Crate-local result type.
pub type Result<T> = std::result::Result<T, MorkError>;

/// Errors returned by the MORK-backed adapter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MorkError {
    /// The requested operation has not been implemented yet.
    Unimplemented(&'static str),
    /// An atom cannot be represented by MORK's current compact encoding.
    ///
    /// MORK's compact tags reserve six effective bits, so arity, distinct
    /// variable references, and symbol byte-length must each be `< 64`.
    UnsupportedEncoding { reason: String },
    /// A byte stream could not be decoded back into a Hyperon atom.
    Codec(String),
    /// A bounded query exceeded its configured budget.
    BudgetExceeded,
    /// On-disk persistence (save/load) failed: an I/O error, or a store shape the
    /// chosen format cannot faithfully round-trip (e.g. grounded atoms in the
    /// binary `.paths` path, whose values live only in the in-memory registry).
    Persistence(String),
}

impl MorkError {
    pub fn unsupported(reason: impl Into<String>) -> Self {
        Self::UnsupportedEncoding {
            reason: reason.into(),
        }
    }

    pub fn codec(reason: impl Into<String>) -> Self {
        Self::Codec(reason.into())
    }

    pub fn persistence(reason: impl Into<String>) -> Self {
        Self::Persistence(reason.into())
    }
}

impl fmt::Display for MorkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unimplemented(operation) => write!(f, "{operation} is not implemented yet"),
            Self::UnsupportedEncoding { reason } => write!(f, "unsupported encoding: {reason}"),
            Self::Codec(reason) => write!(f, "codec error: {reason}"),
            Self::BudgetExceeded => write!(f, "query budget exceeded"),
            Self::Persistence(reason) => write!(f, "persistence error: {reason}"),
        }
    }
}

impl std::error::Error for MorkError {}
