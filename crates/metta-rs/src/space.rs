use std::cell::RefCell;
use std::rc::Rc;

use crate::store::MorkStore;

/// Logical Hyperon space backed by a shared future MORK store.
#[derive(Debug, Clone)]
pub struct MorkSpace {
    store: Rc<RefCell<MorkStore>>,
    namespace: u64,
}

impl MorkSpace {
    /// Create a scaffold space view for a namespace.
    pub fn new(store: Rc<RefCell<MorkStore>>, namespace: u64) -> Self {
        Self { store, namespace }
    }

    /// Namespace id for this logical space.
    pub fn namespace(&self) -> u64 {
        self.namespace
    }

    /// Access the shared scaffold store.
    pub fn store(&self) -> Rc<RefCell<MorkStore>> {
        Rc::clone(&self.store)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn space_tracks_namespace() {
        let store = Rc::new(RefCell::new(MorkStore::new()));
        let space = MorkSpace::new(store, 7);

        assert_eq!(space.namespace(), 7);
    }
}
