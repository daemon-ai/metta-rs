/// Placeholder for converting MORK matches into Hyperon bindings.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct BindingPlan {
    projected_variables: Vec<String>,
}

impl BindingPlan {
    /// Create a binding plan for the variables visible to the caller.
    pub fn new(projected_variables: Vec<String>) -> Self {
        Self {
            projected_variables,
        }
    }

    /// Variables that should be projected into Hyperon's `BindingsSet`.
    pub fn projected_variables(&self) -> &[String] {
        &self.projected_variables
    }
}
