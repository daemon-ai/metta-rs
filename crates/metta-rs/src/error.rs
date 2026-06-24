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
}

impl fmt::Display for MorkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unimplemented(operation) => write!(f, "{operation} is not implemented yet"),
            Self::UnsupportedEncoding { reason } => write!(f, "unsupported encoding: {reason}"),
            Self::Codec(reason) => write!(f, "codec error: {reason}"),
            Self::BudgetExceeded => write!(f, "query budget exceeded"),
        }
    }
}

impl std::error::Error for MorkError {}
