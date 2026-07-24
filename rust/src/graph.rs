pub fn sccs_by<T>(
    items: impl IntoIterator<Item = T>,
    mut follows: impl FnMut(&T, &T) -> bool,
) -> Vec<Vec<T>> {
    try_sccs_by(items, |left, right| {
        Ok::<_, std::convert::Infallible>(follows(left, right))
    })
    .unwrap_or_else(|never| match never {})
}

pub fn try_sccs_by<T, E>(
    items: impl IntoIterator<Item = T>,
    mut follows: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<Vec<Vec<T>>, E> {
    let mut items = items.into_iter().map(Some).collect::<Vec<_>>();
    let mut edges = vec![Vec::new(); items.len()];
    for source in 0..items.len() {
        for sink in 0..items.len() {
            if follows(
                items[source].as_ref().unwrap(),
                items[sink].as_ref().unwrap(),
            )? {
                edges[source].push(sink);
            }
        }
    }

    let mut state = TarjanState {
        next_index: 0,
        indices: vec![None; items.len()],
        low_link: vec![0; items.len()],
        stack: Vec::new(),
        on_stack: vec![false; items.len()],
        components: Vec::new(),
    };
    for node in 0..items.len() {
        if state.indices[node].is_none() {
            strong_connect(node, &edges, &mut state);
        }
    }

    Ok(state
        .components
        .into_iter()
        .map(|component| {
            component
                .into_iter()
                .map(|index| items[index].take().unwrap())
                .collect()
        })
        .collect())
}

struct TarjanState {
    next_index: usize,
    indices: Vec<Option<usize>>,
    low_link: Vec<usize>,
    stack: Vec<usize>,
    on_stack: Vec<bool>,
    components: Vec<Vec<usize>>,
}

fn strong_connect(node: usize, edges: &[Vec<usize>], state: &mut TarjanState) {
    let index = state.next_index;
    state.next_index += 1;
    state.indices[node] = Some(index);
    state.low_link[node] = index;
    state.stack.push(node);
    state.on_stack[node] = true;

    for &successor in &edges[node] {
        if state.indices[successor].is_none() {
            strong_connect(successor, edges, state);
            state.low_link[node] = state.low_link[node].min(state.low_link[successor]);
        } else if state.on_stack[successor] {
            state.low_link[node] = state.low_link[node].min(state.indices[successor].unwrap());
        }
    }

    if state.low_link[node] == state.indices[node].unwrap() {
        let mut component = Vec::new();
        loop {
            let member = state.stack.pop().unwrap();
            state.on_stack[member] = false;
            component.push(member);
            if member == node {
                break;
            }
        }
        component.reverse();
        state.components.push(component);
    }
}
