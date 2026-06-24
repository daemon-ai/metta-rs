use crate::codec::EncodedExpr;

/// Query plan placeholder for future bounded MORK traversal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryPlan {
    pattern: EncodedExpr,
}

impl QueryPlan {
    /// Create a query plan from an encoded pattern.
    pub fn new(pattern: EncodedExpr) -> Self {
        Self { pattern }
    }

    /// Encoded pattern matched by this query.
    pub fn pattern(&self) -> &EncodedExpr {
        &self.pattern
    }
}
