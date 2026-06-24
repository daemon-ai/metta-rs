//! Backend configurations from the integration design (doc 11.1).

use std::str::FromStr;

use hyperon::metta::runner::Metta;
use hyperon_space::DynSpace;
use metta_rs::MorkSpace;
use serde::{Deserialize, Serialize};

/// Benchmark and differential configurations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Backend {
    /// RG: reference interpreter + GroundingSpace (the oracle).
    ReferenceGrounding,
    /// RM: reference interpreter + MorkSpace.
    ReferenceMork,
    /// TM-F: tiered reducer + MorkSpace, compilation disabled (always deopt).
    TieredForcedFallback,
    /// TM-C: tiered reducer + MorkSpace, compilation enabled.
    TieredCompiled,
    /// MK: raw MORK kernel operation (diagnostic only).
    RawMorkKernel,
}

impl Backend {
    /// Short stable id used in records and on the CLI.
    pub fn id(&self) -> &'static str {
        match self {
            Backend::ReferenceGrounding => "RG",
            Backend::ReferenceMork => "RM",
            Backend::TieredForcedFallback => "TM-F",
            Backend::TieredCompiled => "TM-C",
            Backend::RawMorkKernel => "MK",
        }
    }

    /// Whether this backend currently relies on the (unimplemented) MORK-native
    /// reducer. Such backends deoptimize to the reference path today, so their
    /// reducer-specific gates are expected-red.
    pub fn uses_reducer(&self) -> bool {
        matches!(self, Backend::TieredForcedFallback | Backend::TieredCompiled)
    }

    /// Build a fresh `Metta` runner for this backend, with corelib/stdlib loaded
    /// and imported into the top module, so real MeTTa (if/match/let/arithmetic/
    /// types/state) runs identically except for the top-module Space backend.
    ///
    /// RG uses the default `GroundingSpace` top module; RM/TM-*/MK use a
    /// `MorkSpace` top module (corelib/stdlib remain `GroundingSpace` until the
    /// SpaceFactory work). User `&self` atoms and `match &self` therefore route
    /// through the backend's top-module space.
    pub fn build_metta(&self) -> Metta {
        match self {
            Backend::ReferenceGrounding => Metta::new(None),
            Backend::ReferenceMork
            | Backend::TieredForcedFallback
            | Backend::TieredCompiled
            | Backend::RawMorkKernel => {
                let space: DynSpace = MorkSpace::standalone().into();
                Metta::new_with_stdlib_loader(None, Some(space), None)
            }
        }
    }
}

impl FromStr for Backend {
    type Err = String;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "RG" => Ok(Backend::ReferenceGrounding),
            "RM" => Ok(Backend::ReferenceMork),
            "TM-F" => Ok(Backend::TieredForcedFallback),
            "TM-C" => Ok(Backend::TieredCompiled),
            "MK" => Ok(Backend::RawMorkKernel),
            other => Err(format!("unknown backend: {other}")),
        }
    }
}
