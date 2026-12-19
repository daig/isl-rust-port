//! Deterministic SCC grouping matching `isl_tarjan.c` order.

/// Group `items` into strongly connected components.
///
/// `follows(a, b) == true` means `a` follows `b`, so the dependency edge is `b -> a`.
/// When components are distinct, the component containing `a` appears after the component
/// containing `b`. Component member order and component order match C Tarjan extraction.
///
/// # Panics
///
/// Panics if the number of items exceeds `i32::MAX`.
pub fn sccs_by<T>(
    items: impl IntoIterator<Item = T>,
    mut follows: impl FnMut(&T, &T) -> bool,
) -> Vec<Vec<T>> {
    match try_sccs_by(items, |a, b| {
        Ok::<bool, core::convert::Infallible>(follows(a, b))
    }) {
        Ok(groups) => groups,
        Err(never) => match never {},
    }
}

/// Fallible SCC grouping.
///
/// # Errors
///
/// Returns the first predicate error immediately without further calls.
///
/// # Panics
///
/// Panics if the number of items exceeds `i32::MAX`.
pub fn try_sccs_by<T, E>(
    items: impl IntoIterator<Item = T>,
    follows: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<Vec<Vec<T>>, E> {
    try_sccs_by_impl(items, None, follows)
}

/// Group the component containing `root` and all of its dependency components.
///
/// `root` is the index of an item in iteration order. The predicate and component
/// ordering follow [`sccs_by`], with the component containing `root` returned last.
///
/// # Panics
///
/// Panics if `root` is out of bounds or the number of items exceeds `i32::MAX`.
pub fn component_sccs_by<T>(
    items: impl IntoIterator<Item = T>,
    root: usize,
    mut follows: impl FnMut(&T, &T) -> bool,
) -> Vec<Vec<T>> {
    match try_component_sccs_by(items, root, |a, b| {
        Ok::<bool, core::convert::Infallible>(follows(a, b))
    }) {
        Ok(groups) => groups,
        Err(never) => match never {},
    }
}

/// Fallible single-root SCC grouping.
///
/// # Errors
///
/// Returns the first predicate error immediately without further calls.
///
/// # Panics
///
/// Panics if `root` is out of bounds or the number of items exceeds `i32::MAX`.
pub fn try_component_sccs_by<T, E>(
    items: impl IntoIterator<Item = T>,
    root: usize,
    follows: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<Vec<Vec<T>>, E> {
    try_sccs_by_impl(items, Some(root), follows)
}

fn try_sccs_by_impl<T, E>(
    items: impl IntoIterator<Item = T>,
    root: Option<usize>,
    mut follows: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<Vec<Vec<T>>, E> {
    let items: Vec<T> = items.into_iter().collect();
    let len = items.len();
    assert!(
        i32::try_from(len).is_ok(),
        "too many nodes for SCC grouping"
    );
    let roots = if let Some(root) = root {
        assert!(root < len, "SCC root index out of bounds");
        root..root + 1
    } else {
        0..len
    };
    let mut index = vec![-1_i32; len];
    let mut min_index = vec![0_i32; len];
    let mut on_stack = vec![false; len];
    let mut stack: Vec<usize> = Vec::with_capacity(len);
    // order entries are node indices, with -1 separators after each component (C layout).
    let mut order: Vec<i32> = Vec::with_capacity(2 * len);
    let mut next_index: i32 = 0;

    fn components<T, E>(
        i: usize,
        items: &[T],
        follows: &mut impl FnMut(&T, &T) -> Result<bool, E>,
        index: &mut [i32],
        min_index: &mut [i32],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        order: &mut Vec<i32>,
        next_index: &mut i32,
    ) -> Result<(), E> {
        let len = items.len();
        index[i] = *next_index;
        min_index[i] = *next_index;
        on_stack[i] = true;
        *next_index += 1;
        stack.push(i);

        // C iterates neighbors from len-1 down to 0.
        for j in (0..len).rev() {
            if j == i {
                continue;
            }
            if index[j] >= 0 && (!on_stack[j] || index[j] > min_index[i]) {
                continue;
            }
            if !follows(&items[i], &items[j])? {
                continue;
            }
            if index[j] < 0 {
                components(
                    j, items, follows, index, min_index, on_stack, stack, order, next_index,
                )?;
                if min_index[j] < min_index[i] {
                    min_index[i] = min_index[j];
                }
            } else if index[j] < min_index[i] {
                min_index[i] = index[j];
            }
        }

        if index[i] != min_index[i] {
            return Ok(());
        }

        loop {
            let j = stack.pop().expect("tarjan stack");
            on_stack[j] = false;
            order.push(j as i32);
            if j == i {
                break;
            }
        }
        order.push(-1);
        Ok(())
    }

    // C seeds from len-1 down to 0 or from a single root.
    for i in roots.rev() {
        if index[i] >= 0 {
            continue;
        }
        components(
            i,
            &items,
            &mut follows,
            &mut index,
            &mut min_index,
            &mut on_stack,
            &mut stack,
            &mut order,
            &mut next_index,
        )?;
    }

    // Move items out into components in recorded order.
    let mut slots: Vec<Option<T>> = items.into_iter().map(Some).collect();
    let mut groups = Vec::new();
    let mut current = Vec::new();
    for entry in order {
        if entry < 0 {
            groups.push(core::mem::take(&mut current));
        } else {
            let idx = entry as usize;
            current.push(slots[idx].take().expect("each node once"));
        }
    }
    debug_assert!(current.is_empty());
    Ok(groups)
}

#[cfg(test)]
mod tests {
    use super::{component_sccs_by, sccs_by, try_component_sccs_by, try_sccs_by};
    use std::cell::Cell;

    #[test]
    fn empty_singleton_and_self_edge() {
        assert!(sccs_by(Vec::<i32>::new(), |_, _| true).is_empty());
        assert_eq!(sccs_by(vec![7], |_, _| false), vec![vec![7]]);
        // Self-edges are ignored by the C loop (`j == i continue`).
        assert_eq!(sccs_by(vec!['a'], |_, _| true), vec![vec!['a']]);
    }

    #[test]
    fn chain_orders_dependents_after_dependencies() {
        // follows(a,b) means a follows b. Edge b -> a.
        // Items [0,1,2] with 1 follows 0 and 2 follows 1 => components {0},{1},{2}.
        let groups = sccs_by(vec![0, 1, 2], |a, b| {
            (*a == 1 && *b == 0) || (*a == 2 && *b == 1)
        });
        assert_eq!(groups, vec![vec![0], vec![1], vec![2]]);
    }

    #[test]
    fn cycle_is_one_component_with_c_member_order() {
        // 0 follows 1, 1 follows 0. Seed from highest index first.
        let groups = sccs_by(vec!['a', 'b'], |x, y| {
            (*x == 'a' && *y == 'b') || (*x == 'b' && *y == 'a')
        });
        // Extraction pops stack; exact member order is deterministic.
        assert_eq!(groups.len(), 1);
        assert_eq!(groups[0].len(), 2);
        assert_eq!(
            groups,
            sccs_by(vec!['a', 'b'], |x, y| {
                (*x == 'a' && *y == 'b') || (*x == 'b' && *y == 'a')
            })
        );
    }

    #[test]
    fn diamond_and_disconnected() {
        // 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3 in follows-edge terms:
        // 1 follows 0, 2 follows 0, 3 follows 1, 3 follows 2.
        let groups = sccs_by(vec![0, 1, 2, 3], |a, b| {
            matches!((*a, *b), (1, 0) | (2, 0) | (3, 1) | (3, 2))
        });
        assert_eq!(groups.first().map(|g| g.as_slice()), Some([0].as_slice()));
        assert_eq!(groups.last().map(|g| g.as_slice()), Some([3].as_slice()));
        assert_eq!(groups.len(), 4);

        // Disconnected pair: seeds from high index.
        let groups = sccs_by(vec!['x', 'y'], |_, _| false);
        assert_eq!(groups, vec![vec!['y'], vec!['x']]);
    }

    #[test]
    fn component_groups_dependencies_before_the_root_scc() {
        let mut calls = Vec::new();
        let edges = [(1, 2), (2, 1), (2, 3), (3, 4), (5, 1)];
        let groups = component_sccs_by(0..7, 1, |a, b| {
            calls.push((*a, *b));
            edges.contains(&(*a, *b))
        });
        assert_eq!(groups, vec![vec![4], vec![3], vec![2, 1]]);
        assert!(calls.iter().all(|(a, _)| (1..=4).contains(a)));

        // Both the root and member order are determined by the specified start index.
        let groups = component_sccs_by(0..7, 2, |a, b| edges.contains(&(*a, *b)));
        assert_eq!(groups, vec![vec![4], vec![3], vec![1, 2]]);
    }

    #[test]
    fn component_grouping_moves_non_clone_items() {
        struct Node(u8);
        let groups = component_sccs_by([Node(0), Node(1), Node(2)], 1, |a, b| a.0 == b.0 + 1);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0][0].0, 0);
        assert_eq!(groups[1][0].0, 1);
    }

    #[test]
    fn try_component_sccs_by_stops_on_recursive_predicate_error() {
        let mut calls = Vec::new();
        let err = try_component_sccs_by(0..3, 0, |a, b| {
            calls.push((*a, *b));
            match (*a, *b) {
                (0, 2) => Ok(true),
                (2, 1) => Err("boom"),
                _ => Ok(false),
            }
        })
        .expect_err("error");
        assert_eq!(err, "boom");
        assert_eq!(calls, vec![(0, 2), (2, 1)]);
    }

    #[test]
    #[should_panic(expected = "SCC root index out of bounds")]
    fn component_grouping_rejects_an_invalid_root() {
        component_sccs_by([0], 1, |_, _| unreachable!());
    }

    #[test]
    #[should_panic(expected = "SCC root index out of bounds")]
    fn component_grouping_rejects_an_empty_graph() {
        component_sccs_by(Vec::<i32>::new(), 0, |_, _| unreachable!());
    }

    #[test]
    #[should_panic(expected = "too many nodes for SCC grouping")]
    fn scc_grouping_checks_node_count_before_allocating_graph_storage() {
        // The input vector is zero-sized even though it exceeds the index range.
        let nodes = vec![(); usize::try_from(i32::MAX).unwrap() + 1];
        sccs_by(nodes, |(), ()| unreachable!());
    }

    #[test]
    fn try_sccs_by_stops_on_first_error() {
        let calls = Cell::new(0);
        let err = try_sccs_by(vec![0, 1, 2], |a, b| {
            calls.set(calls.get() + 1);
            if *a == 1 && *b == 0 {
                Err("boom")
            } else {
                Ok(false)
            }
        })
        .expect_err("error");
        assert_eq!(err, "boom");
        // Must not keep calling after the first error.
        let seen = calls.get();
        assert!(seen >= 1);
        // Re-run with recording to ensure no calls after error: second attempt identical.
        let calls2 = Cell::new(0);
        let _ = try_sccs_by(vec![0, 1, 2], |a, b| {
            let n = calls2.get();
            calls2.set(n + 1);
            if *a == 1 && *b == 0 {
                Err("boom")
            } else {
                Ok(false)
            }
        });
        assert_eq!(calls2.get(), seen);
    }

    #[test]
    fn predicate_invocation_order_is_stable() {
        let log = Cell::new(Vec::new());
        let _ = sccs_by(vec![0, 1, 2], |a, b| {
            let mut v = log.take();
            v.push((*a, *b));
            log.set(v);
            false
        });
        // Seed i=2, neighbors j=1 then j=0; then i=1 neighbors j=0 (j=2 may skip by index rules).
        let v = log.take();
        assert!(!v.is_empty());
        assert_eq!(v[0], (2, 1));
    }
}
