/// Shared backing store for future MORK kernel state.
#[derive(Debug, Default)]
pub struct MorkStore {
    next_occurrence: u64,
}

impl MorkStore {
    /// Create an empty scaffold store.
    pub fn new() -> Self {
        Self::default()
    }

    /// Reserve the next occurrence id used to preserve duplicate atoms.
    pub fn allocate_occurrence(&mut self) -> u64 {
        let occurrence = self.next_occurrence;
        self.next_occurrence = self.next_occurrence.saturating_add(1);
        occurrence
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn occurrence_ids_are_monotonic() {
        let mut store = MorkStore::new();

        assert_eq!(store.allocate_occurrence(), 0);
        assert_eq!(store.allocate_occurrence(), 1);
    }
}
