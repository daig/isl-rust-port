//! Generic graph algorithms.

use std::convert::Infallible;

#[derive(Clone, Copy)]
struct Node {
    index: Option<usize>,
    low_link: usize,
    on_stack: bool,
}

struct Tarjan {
    nodes: Vec<Node>,
    stack: Vec<usize>,
    next_index: usize,
    components: Vec<Vec<usize>>,
}

impl Tarjan {
    fn new(len: usize) -> Self {
        Self {
            nodes: vec![
                Node {
                    index: None,
                    low_link: 0,
                    on_stack: false,
                };
                len
            ],
            stack: Vec::with_capacity(len),
            next_index: 0,
            components: Vec::new(),
        }
    }

    fn visit<T, E, F>(
        &mut self,
        item: usize,
        items: &[T],
        follows: &mut F,
    ) -> Result<(), E>
    where
        F: FnMut(&T, &T) -> Result<bool, E>,
    {
        let index = self.next_index;
        self.nodes[item] = Node {
            index: Some(index),
            low_link: index,
            on_stack: true,
        };
        self.next_index += 1;
        self.stack.push(item);

        for candidate in (0..items.len()).rev() {
            if candidate == item {
                continue;
            }
            if let Some(candidate_index) = self.nodes[candidate].index {
                if !self.nodes[candidate].on_stack
                    || candidate_index > self.nodes[item].low_link
                {
                    continue;
                }
            }

            if !follows(&items[item], &items[candidate])? {
                continue;
            }

            if self.nodes[candidate].index.is_none() {
                self.visit(candidate, items, follows)?;
                self.nodes[item].low_link = self.nodes[item]
                    .low_link
                    .min(self.nodes[candidate].low_link);
            } else {
                self.nodes[item].low_link = self.nodes[item]
                    .low_link
                    .min(self.nodes[candidate].index.expect("visited node"));
            }
        }

        if self.nodes[item].index != Some(self.nodes[item].low_link) {
            return Ok(());
        }

        let mut component = Vec::new();
        loop {
            let member = self
                .stack
                .pop()
                .expect("Tarjan root must remain on the stack");
            self.nodes[member].on_stack = false;
            component.push(member);
            if member == item {
                break;
            }
        }
        self.components.push(component);
        Ok(())
    }
}

/// Groups owned items into strongly connected components.
///
/// `follows(a, b)` defines an edge from `b` to `a`. Components therefore
/// precede every distinct component that follows them. Traversal and member
/// order match isl's Tarjan utility: roots and candidate vertices are visited
/// in reverse input order, popped members retain stack order, and a single SCC
/// retains the original input order.
pub fn try_sccs_by<T, E>(
    items: impl IntoIterator<Item = T>,
    mut follows: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<Vec<Vec<T>>, E> {
    let items: Vec<T> = items.into_iter().collect();
    if items.is_empty() {
        return Ok(Vec::new());
    }
    if items.len() == 1 {
        return Ok(vec![items]);
    }

    let mut tarjan = Tarjan::new(items.len());
    for item in (0..items.len()).rev() {
        if tarjan.nodes[item].index.is_none() {
            tarjan.visit(item, &items, &mut follows)?;
        }
    }

    if tarjan.components.len() == 1 {
        return Ok(vec![items]);
    }

    let mut owned: Vec<Option<T>> = items.into_iter().map(Some).collect();
    Ok(tarjan
        .components
        .into_iter()
        .map(|component| {
            component
                .into_iter()
                .map(|position| {
                    owned[position]
                        .take()
                        .expect("each graph vertex occurs in one SCC")
                })
                .collect()
        })
        .collect())
}

/// Infallible form of [`try_sccs_by`].
pub fn sccs_by<T>(
    items: impl IntoIterator<Item = T>,
    mut follows: impl FnMut(&T, &T) -> bool,
) -> Vec<Vec<T>> {
    match try_sccs_by(items, |lhs, rhs| {
        Ok::<bool, Infallible>(follows(lhs, rhs))
    }) {
        Ok(components) => components,
        Err(never) => match never {},
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;

    use super::*;

    #[test]
    fn empty_singleton_disconnected_and_dag_order_match_isl() {
        let mut calls = 0;
        let empty = sccs_by(Vec::<usize>::new(), |_, _| {
            calls += 1;
            false
        });
        assert!(empty.is_empty());
        let singleton = sccs_by([7], |_, _| {
            calls += 1;
            true
        });
        assert_eq!(singleton, vec![vec![7]]);
        assert_eq!(calls, 0);

        let mut pairs = Vec::new();
        let disconnected = sccs_by(0..4, |lhs, rhs| {
            pairs.push((*lhs, *rhs));
            false
        });
        assert_eq!(
            disconnected,
            vec![vec![3], vec![2], vec![1], vec![0]]
        );
        assert!(pairs.iter().all(|(lhs, rhs)| lhs != rhs));

        let dag = sccs_by(0..4, |lhs, rhs| lhs > rhs);
        assert_eq!(dag, vec![vec![0], vec![1], vec![2], vec![3]]);
    }

    #[test]
    fn cycles_have_deterministic_component_and_member_order() {
        let cycle = |lhs: &usize, rhs: &usize| {
            matches!((*lhs, *rhs), (2, 0) | (0, 1) | (1, 2))
        };
        assert_eq!(sccs_by(0..3, cycle), vec![vec![0, 1, 2]]);

        let follows = |lhs: &usize, rhs: &usize| {
            matches!((*lhs, *rhs), (0, 1) | (1, 0) | (2, 1))
        };
        assert_eq!(
            sccs_by(0..4, follows),
            vec![vec![3], vec![0, 1], vec![2]]
        );
    }

    #[derive(Debug, Eq, PartialEq)]
    struct CallbackError(&'static str);

    #[test]
    fn fallible_form_returns_the_first_callback_error_unchanged() {
        let mut calls = Vec::new();
        let result = try_sccs_by(0..4, |lhs, rhs| {
            calls.push((*lhs, *rhs));
            if (*lhs, *rhs) == (3, 1) {
                Err(CallbackError("stop"))
            } else {
                Ok(false)
            }
        });
        assert_eq!(result, Err(CallbackError("stop")));
        assert_eq!(calls, vec![(3, 2), (3, 1)]);
    }

    struct DropItem {
        id: usize,
        drops: Rc<Cell<usize>>,
    }

    impl Drop for DropItem {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
        }
    }

    #[test]
    fn callback_error_drops_every_consumed_item() {
        let drops = Rc::new(Cell::new(0));
        let items: Vec<_> = (0..5)
            .map(|id| DropItem {
                id,
                drops: Rc::clone(&drops),
            })
            .collect();
        let result = try_sccs_by(items, |lhs, rhs| {
            let _ = (lhs.id, rhs.id);
            Err::<bool, _>(CallbackError("owned"))
        });
        assert!(matches!(result, Err(CallbackError("owned"))));
        assert_eq!(drops.get(), 5);
    }

    #[test]
    fn infallible_and_fallible_forms_are_equivalent() {
        for mask in 0_u16..256 {
            let follows = |lhs: &usize, rhs: &usize| {
                let bit = lhs * 3 + rhs;
                lhs != rhs && mask & (1 << bit) != 0
            };
            let infallible = sccs_by(0..3, follows);
            let fallible = try_sccs_by(0..3, |lhs, rhs| {
                Ok::<_, CallbackError>(follows(lhs, rhs))
            })
            .unwrap();
            assert_eq!(infallible, fallible);
        }
    }

    #[test]
    fn exhaustive_four_vertex_partitions_obey_reachability_and_order() {
        let pairs: Vec<_> = (0..4)
            .flat_map(|lhs| {
                (0..4)
                    .filter(move |rhs| *rhs != lhs)
                    .map(move |rhs| (lhs, rhs))
            })
            .collect();

        for mask in 0_u16..(1 << pairs.len()) {
            let mut follows = [[false; 4]; 4];
            for (bit, &(lhs, rhs)) in pairs.iter().enumerate() {
                follows[lhs][rhs] = mask & (1 << bit) != 0;
            }
            let components =
                sccs_by(0..4, |lhs, rhs| follows[*lhs][*rhs]);

            let mut component_of = [usize::MAX; 4];
            for (component, members) in components.iter().enumerate() {
                for &member in members {
                    assert_eq!(component_of[member], usize::MAX);
                    component_of[member] = component;
                }
            }
            assert!(component_of.iter().all(|&index| index != usize::MAX));

            let mut reachable = [[false; 4]; 4];
            for vertex in 0..4 {
                reachable[vertex][vertex] = true;
            }
            for (follower, row) in follows.iter().enumerate() {
                for (predecessor, &edge) in row.iter().enumerate() {
                    reachable[predecessor][follower] |= edge;
                }
            }
            for middle in 0..4 {
                for from in 0..4 {
                    for to in 0..4 {
                        reachable[from][to] |=
                            reachable[from][middle] && reachable[middle][to];
                    }
                }
            }

            for lhs in 0..4 {
                for rhs in 0..4 {
                    assert_eq!(
                        component_of[lhs] == component_of[rhs],
                        reachable[lhs][rhs] && reachable[rhs][lhs],
                        "mask={mask:#05x}, lhs={lhs}, rhs={rhs}, components={components:?}"
                    );
                    if follows[lhs][rhs]
                        && component_of[lhs] != component_of[rhs]
                    {
                        assert!(component_of[rhs] < component_of[lhs]);
                    }
                }
            }
        }
    }
}
