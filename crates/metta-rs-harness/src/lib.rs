/// Benchmark and differential configurations from the integration design.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    /// Reference interpreter + GroundingSpace.
    ReferenceGrounding,
    /// Reference interpreter + MorkSpace.
    ReferenceMork,
    /// Tiered reducer + MorkSpace, compilation disabled.
    TieredForcedFallback,
    /// Tiered reducer + MorkSpace, compilation enabled.
    TieredCompiled,
    /// Raw MORK kernel operation for diagnostics.
    RawMorkKernel,
}

/// Minimal run record emitted by the scaffold harness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunRecord {
    pub backend: Backend,
    pub scenario_id: String,
}

/// Return a scaffold run record for a backend/scenario pair.
pub fn run_placeholder(backend: Backend, scenario_id: impl Into<String>) -> RunRecord {
    RunRecord {
        backend,
        scenario_id: scenario_id.into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_backend_and_scenario() {
        let record = run_placeholder(Backend::ReferenceGrounding, "smoke");

        assert_eq!(record.backend, Backend::ReferenceGrounding);
        assert_eq!(record.scenario_id, "smoke");
    }
}
