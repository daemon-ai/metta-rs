use crate::error::{MorkError, Result};

/// Placeholder reducer mode for the tiered MORK-native reducer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReducerMode {
    Reference,
    MorkCompiled,
}

/// Reducer scaffold.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MorkReducer {
    mode: ReducerMode,
}

impl MorkReducer {
    /// Create a reducer placeholder in the requested mode.
    pub fn new(mode: ReducerMode) -> Self {
        Self { mode }
    }

    /// Current reducer mode.
    pub fn mode(&self) -> ReducerMode {
        self.mode
    }

    /// Execute a reduction once the reducer is implemented.
    pub fn reduce_placeholder(&self) -> Result<()> {
        Err(MorkError::Unimplemented("MORK-native reduction"))
    }
}
