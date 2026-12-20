use crate::relation::check_named_alignment;
use crate::{BasicMap, Context, IslError, IslResult, Map, MapDim, MapSpace, Set, Space};
use std::collections::VecDeque;

/// Restriction on a source search. An output restriction filters the selected
/// last source, while an input restriction changes the candidates and sinks
/// considered by the search.
#[derive(Clone, Debug)]
pub enum AccessRestriction {
    Empty,
    None,
    Input(Set, Set),
    Output(Set),
}

impl AccessRestriction {
    /// Exclude all source candidates.
    #[must_use]
    pub const fn empty() -> Self {
        Self::Empty
    }

    /// Leave the search unrestricted.
    #[must_use]
    pub const fn none() -> Self {
        Self::None
    }

    /// Restrict the source candidates and the sink instances before optimization.
    ///
    /// # Panics
    ///
    /// Panics if the sets belong to different contexts.
    #[must_use]
    pub fn input(source: Set, sink: Set) -> Self {
        source.ctx().assert_same(sink.ctx());
        Self::Input(source, sink)
    }

    /// Restrict the selected sources after optimization.
    #[must_use]
    pub fn output(source: Set) -> Self {
        Self::Output(source)
    }
}

/// Returns twice the shared loop depth plus one when the first access
/// precedes the second within their innermost shared loop.
pub type AccessLevelBefore<T> = dyn Fn(&T, &T) -> usize;

type LevelBefore<T> = dyn Fn(&T, &T) -> IslResult<usize>;
type Coscheduled<T> = dyn Fn(&T, &T) -> IslResult<bool>;
type Restrict<T> = dyn Fn(&Map, &Set, &T, bool) -> IslResult<AccessRestriction>;

struct Source<T> {
    map: Map,
    payload: T,
}

/// Dependence input for a single sink relation and sources to the same array.
pub struct AccessInfo<T = ()> {
    sink: Map,
    sink_payload: T,
    must: Vec<Source<T>>,
    may: VecDeque<Source<T>>,
    level_before: Box<LevelBefore<T>>,
    coscheduled: Option<Box<Coscheduled<T>>>,
    restrict: Option<Box<Restrict<T>>>,
}

/// Dependences for one sink relation and the sink accesses without a source.
pub struct Flow<T = ()> {
    sources: Vec<SourceFlow<T>>,
    must_no_source: Set,
    may_no_source: Set,
}

struct SourceFlow<T> {
    payload: T,
    must: Option<Map>,
    may: Map,
}

impl<T> Flow<T> {
    /// Context shared by the sink and its sources.
    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.must_no_source.ctx()
    }

    /// Visit each nonempty dependence with its certainty and source payload.
    ///
    /// # Errors
    ///
    /// Returns the first callback error or an interruption.
    pub fn try_foreach(&self, mut f: impl FnMut(Map, bool, &T) -> IslResult<()>) -> IslResult<()> {
        self.ctx().check_tick()?;
        for source in &self.sources {
            self.ctx().check_tick()?;
            if let Some(must) = source.must.as_ref().filter(|map| !map.plain_is_empty()) {
                f(must.clone(), true, &source.payload)?;
            }
            if !source.may.plain_is_empty() {
                f(source.may.clone(), false, &source.payload)?;
            }
        }
        Ok(())
    }

    /// Visit each nonempty dependence with its certainty and source payload.
    ///
    /// # Panics
    ///
    /// Panics if interrupted.
    pub fn foreach(&self, mut f: impl FnMut(Map, bool, &T)) {
        self.try_foreach(|dep, must, payload| {
            f(dep, must, payload);
            Ok(())
        })
        .expect("flow traversal interrupted");
    }

    /// Return the sink accesses definitely without a source when `must` is
    /// true, or possibly without a source but outside that definite subset
    /// when `must` is false.
    ///
    /// # Errors
    ///
    /// Returns an error if interrupted.
    pub fn try_no_source(&self, must: bool) -> IslResult<Map> {
        if must {
            self.must_no_source.clone().try_unwrap()
        } else {
            self.may_no_source.clone().try_unwrap()
        }
    }

    /// Return the requested subset of sink accesses without a source.
    ///
    /// # Panics
    ///
    /// Panics if interrupted.
    #[must_use]
    pub fn no_source(&self, must: bool) -> Map {
        self.try_no_source(must)
            .expect("flow no-source query failed")
    }
}

impl<T> AccessInfo<T> {
    /// Start an analysis for a sink and its user payload.
    #[must_use]
    pub fn new(sink: Map, payload: T, level_before: impl Fn(&T, &T) -> usize + 'static) -> Self {
        Self::new_fallible(sink, payload, move |a, b| Ok(level_before(a, b)))
    }

    pub(super) fn new_fallible(
        sink: Map,
        sink_payload: T,
        level_before: impl Fn(&T, &T) -> IslResult<usize> + 'static,
    ) -> Self {
        Self {
            sink,
            sink_payload,
            must: Vec::new(),
            may: VecDeque::new(),
            level_before: Box::new(level_before),
            coscheduled: None,
            restrict: None,
        }
    }

    /// Context of the sink.
    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.sink.ctx()
    }

    /// Add a definite or possible source with its user payload.
    ///
    /// # Panics
    ///
    /// Panics if the source belongs to a different context.
    #[must_use]
    pub fn add_source(
        mut self,
        map: impl std::borrow::Borrow<Map>,
        must: bool,
        payload: T,
    ) -> Self {
        let map = map.borrow().clone();
        self.ctx().assert_same(map.ctx());
        if must {
            self.must.push(Source { map, payload });
            // C inserts the must source into the first may slot and moves
            // that may source to the end of the list.
            if let Some(first_may) = self.may.pop_front() {
                self.may.push_back(first_may);
            }
        } else {
            self.may.push_back(Source { map, payload });
        }
        self
    }

    /// Specify which pairs of accesses may occur at the same schedule point.
    #[must_use]
    pub fn set_coscheduled(self, f: impl Fn(&T, &T) -> bool + 'static) -> Self {
        self.set_coscheduled_fallible(move |a, b| Ok(f(a, b)))
    }

    pub(super) fn set_coscheduled_fallible(
        mut self,
        f: impl Fn(&T, &T) -> IslResult<bool> + 'static,
    ) -> Self {
        self.coscheduled = Some(Box::new(f));
        self
    }

    /// Supply restrictions before lexicographic maximization of definite
    /// sources. The callback receives the sink-to-source candidate relation,
    /// sink instance set, source payload, and source certainty.
    #[must_use]
    pub fn set_restrict(
        mut self,
        f: impl Fn(&Map, &Set, &T, bool) -> IslResult<AccessRestriction> + 'static,
    ) -> Self {
        self.restrict = Some(Box::new(f));
        self
    }

    /// Compute the dependences, projecting accessed elements out of them.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid access spaces, unbounded optimization,
    /// callback errors, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if a callback returns sets from a different context.
    pub fn try_compute_flow(self) -> IslResult<Flow<T>> {
        let mut flow = self.compute_full_flow()?;
        for source in &mut flow.sources {
            flow.must_no_source.ctx().check_tick()?;
            source.must = source
                .must
                .take()
                .map(Map::try_range_factor_domain)
                .transpose()?;
            source.may = source.may.clone().try_range_factor_domain()?;
        }
        Ok(flow)
    }

    /// Compute the dependences, projecting accessed elements out of them.
    ///
    /// # Panics
    ///
    /// Panics if the computation fails or is interrupted.
    #[must_use]
    #[track_caller]
    pub fn compute_flow(self) -> Flow<T> {
        self.try_compute_flow()
            .expect("could not compute access flow")
    }

    pub(super) fn compute_full_flow(mut self) -> IslResult<Flow<T>> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        self.align_access_parameters()?;
        self.sort_must_sources()?;

        let sink = self.sink.clone().try_range_map()?;
        let projection = self
            .restrict
            .as_ref()
            .map(|_| self.sink.clone().try_domain_map())
            .transpose()?;
        let mut definite = Vec::with_capacity(self.must.len());
        let mut possible = Vec::with_capacity(self.may.len());
        let sink_domain = domain_space(&sink);
        for source in &self.must {
            ctx.check_tick()?;
            let empty = Map::empty(MapSpace::from_domain_and_range(
                domain_space(&source.map),
                sink_domain.clone(),
            ));
            definite.push(DefiniteFlow {
                must: empty.clone(),
                may: empty,
            });
        }
        for source in &self.may {
            ctx.check_tick()?;
            possible.push(Map::empty(MapSpace::from_domain_and_range(
                domain_space(&source.map),
                sink_domain.clone(),
            )));
        }

        let search = Search {
            input: &self,
            sink,
            projection,
        };
        let unmatched = search.sink.clone().try_domain()?;
        let (must_no_source, may_no_source) = if definite.is_empty() {
            search.memory_flow(&mut possible, unmatched)?
        } else {
            search.value_flow(&mut definite, &mut possible, unmatched)?
        };
        let mut sources = Vec::with_capacity(self.must.len() + self.may.len());
        for (source, result) in self.must.into_iter().zip(definite) {
            ctx.check_tick()?;
            sources.push(SourceFlow {
                payload: source.payload,
                must: Some(result.must),
                may: result.may,
            });
        }
        for (source, may) in self.may.into_iter().zip(possible) {
            ctx.check_tick()?;
            sources.push(SourceFlow {
                payload: source.payload,
                must: None,
                may,
            });
        }
        Ok(Flow {
            sources,
            must_no_source,
            may_no_source,
        })
    }

    fn align_access_parameters(&mut self) -> IslResult<()> {
        let ctx = self.ctx().clone();
        let mut parameters = self.sink.space().clone().params();
        for source in self.must.iter().chain(&self.may) {
            ctx.check_tick()?;
            check_named_alignment(&parameters, source.map.space())?;
            parameters = parameters.align_params(source.map.space());
        }
        self.sink = self.sink.clone().align_params(parameters.clone());
        let array = range_space(&self.sink);
        for source in self.must.iter_mut().chain(&mut self.may) {
            ctx.check_tick()?;
            source.map = source.map.clone().align_params(parameters.clone());
            if range_space(&source.map) != array {
                return Err(IslError::Invalid(
                    "accesses must share an array space".into(),
                ));
            }
        }
        Ok(())
    }

    fn sort_must_sources(&mut self) -> IslResult<()> {
        let ctx = self.ctx().clone();
        // Use a fallible merge sort because the order callback can describe
        // incomparable accesses.
        if self.must.len() < 2 {
            return Ok(());
        }
        let mut indices = Vec::with_capacity(self.must.len());
        let mut hashes = Vec::with_capacity(self.must.len());
        for index in 0..self.must.len() {
            ctx.check_tick()?;
            indices.push(index);
            hashes.push(std::cell::Cell::new(None));
        }
        let mut scratch = indices.clone();
        let hash = |i: usize| -> IslResult<u32> {
            if let Some(hash) = hashes[i].get() {
                return Ok(hash);
            }
            let hash = self.must[i].map.try_flow_order_hash()?;
            hashes[i].set(Some(hash));
            Ok(hash)
        };
        sort_indices(
            &mut indices,
            &mut scratch,
            &|a, b| {
                ctx.check_tick()?;
                if self.before(&self.must[a], &self.must[b].payload)? % 2 == 1 {
                    return Ok(true);
                }
                if self.before(&self.must[b], &self.must[a].payload)? % 2 == 1 {
                    return Ok(false);
                }
                Ok(hash(a)? <= hash(b)?)
            },
            &ctx,
        )?;
        let mut original = Vec::with_capacity(self.must.len());
        for source in std::mem::take(&mut self.must) {
            ctx.check_tick()?;
            original.push(Some(source));
        }
        self.must = Vec::with_capacity(original.len());
        for index in indices {
            ctx.check_tick()?;
            self.must
                .push(original[index].take().expect("sorted source index"));
        }
        Ok(())
    }

    fn before(&self, first: &Source<T>, second: &T) -> IslResult<usize> {
        (self.level_before)(&first.payload, second)
    }
}

fn sort_indices(
    indices: &mut [usize],
    scratch: &mut [usize],
    precedes: &impl Fn(usize, usize) -> IslResult<bool>,
    ctx: &Context,
) -> IslResult<()> {
    ctx.check_tick()?;
    if indices.len() < 2 {
        return Ok(());
    }
    let mid = indices.len().div_ceil(2);
    let (left, right) = indices.split_at_mut(mid);
    sort_indices(right, &mut scratch[mid..], precedes, ctx)?;
    sort_indices(left, &mut scratch[..mid], precedes, ctx)?;
    let (mut i, mut j, mut n) = (0, 0, 0);
    while i < left.len() && j < right.len() {
        ctx.check_tick()?;
        if precedes(left[i], right[j])? {
            scratch[n] = left[i];
            i += 1;
        } else {
            scratch[n] = right[j];
            j += 1;
        }
        n += 1;
    }
    scratch[n..n + left.len() - i].copy_from_slice(&left[i..]);
    scratch[n + left.len() - i..].copy_from_slice(&right[j..]);
    indices.copy_from_slice(scratch);
    Ok(())
}

fn space(map: &Map) -> MapSpace {
    map.map_space()
}

pub(super) fn domain_space(map: &Map) -> crate::SetSpace {
    space(map).domain()
}

pub(super) fn range_space(map: &Map) -> crate::SetSpace {
    space(map).range()
}

fn depth(space: &Space) -> usize {
    2 * space
        .tuple_dim(crate::SpaceTuple::In)
        .expect("access domain arity")
        + 1
}

fn can_precede(shared: usize, level: usize) -> bool {
    shared >= level && (level.is_multiple_of(2) || level == shared)
}

fn equal_prefix(space: MapSpace, n: usize) -> IslResult<BasicMap> {
    if n > space.as_space().tuple_dim(crate::SpaceTuple::In).unwrap()
        || n > space.as_space().tuple_dim(crate::SpaceTuple::Out).unwrap()
    {
        return Err(IslError::Invalid(
            "shared loop depth exceeds access dimensions".into(),
        ));
    }
    let mut equal = BasicMap::universe(space);
    for i in 0..n {
        equal = equal.try_equate(MapDim::In, i, MapDim::Out, i)?;
    }
    Ok(equal)
}

fn after_at_level(space: MapSpace, level: usize) -> IslResult<Map> {
    let n = (level - 1) / 2;
    let mut relation = equal_prefix(space, n)?;
    if level.is_multiple_of(2) {
        relation = relation.try_order_gt(MapDim::In, n, MapDim::Out, n)?;
    }
    Ok(Map::from_basic_map(relation))
}

struct DefiniteFlow {
    must: Map,
    may: Map,
}

struct Search<'a, T> {
    input: &'a AccessInfo<T>,
    sink: Map,
    projection: Option<Map>,
}

impl<T> Search<'_, T> {
    fn memory_flow(&self, dependences: &mut [Map], unmatched: Set) -> IslResult<(Set, Set)> {
        let mut must_no_source = unmatched.clone();
        for (source, result) in self.input.may.iter().zip(dependences) {
            self.sink.ctx().check_tick()?;
            let level = self.input.before(source, &self.input.sink_payload)?;
            let space = space(result);
            let before = if level.is_multiple_of(2) {
                Map::try_lex_lt_first(space, level / 2)?
            } else {
                Map::try_lex_le_first(space, level / 2)?
            };
            *result = source
                .map
                .clone()
                .try_apply_range(self.sink.clone().try_reverse_for_predicate()?)?
                .try_intersect(before)?;
            must_no_source = must_no_source.try_subtract(result.clone().try_range()?)?;
        }
        let may_no_source = unmatched.try_subtract(must_no_source.clone())?;
        Ok((must_no_source, may_no_source))
    }

    // Candidate sink-to-source relation. The sink domain is [Sink -> Data].
    fn candidates(&self, source: &Source<T>, level: usize) -> IslResult<Map> {
        let dep = self
            .sink
            .clone()
            .try_apply_range(source.map.clone().try_reverse_for_predicate()?)?;
        let after = after_at_level(space(&dep), level)?;
        dep.try_intersect(after)
    }

    fn last_source(
        &self,
        mut candidates: Map,
        mut sinks: Set,
        source: &Source<T>,
    ) -> IslResult<(Map, Set)> {
        let mut output = None;
        if let (Some(callback), Some(projection)) = (&self.input.restrict, &self.projection) {
            let map = candidates.clone().try_apply_domain(projection.clone())?;
            let sink = sinks.clone().try_apply(projection.clone())?;
            match callback(&map, &sink, &source.payload, true)? {
                AccessRestriction::Empty => candidates = Map::empty(space(&candidates)),
                AccessRestriction::None => {}
                AccessRestriction::Input(source, sink) => {
                    candidates.ctx().assert_same(source.ctx());
                    candidates.ctx().assert_same(sink.ctx());
                    candidates = candidates.try_intersect_range(source)?;
                    sinks = sinks.try_intersect(
                        sink.try_apply(projection.clone().try_reverse_for_predicate()?)?,
                    )?;
                }
                AccessRestriction::Output(source) => {
                    candidates.ctx().assert_same(source.ctx());
                    output = Some(source);
                }
            }
        }
        let (mut best, rest) = candidates.try_partial_lexmax(sinks)?;
        if let Some(output) = output {
            best = best.try_intersect_range(output)?;
        }
        Ok((best.try_reverse_for_predicate()?, rest))
    }

    // Narrow the candidates to sources after the source of an existing
    // dependence and before its sink.
    fn later_candidates(
        &self,
        old: &Map,
        source: &Source<T>,
        before: usize,
        after: usize,
    ) -> IslResult<Map> {
        let dep = self.candidates(source, before)?;
        let order = MapSpace::from_domain_and_range(domain_space(&source.map), domain_space(old));
        let later = after_at_level(order, after)?
            .try_apply_range(old.clone())?
            .try_reverse_for_predicate()?;
        dep.try_intersect(later)
    }

    fn intermediate_sources(
        &self,
        relations: &mut [Map],
        current: usize,
        sink_level: usize,
    ) -> IslResult<()> {
        if relations[current].plain_is_empty() {
            return Ok(());
        }
        let source = &self.input.must[current];
        for earlier in (0..current).rev() {
            self.sink.ctx().check_tick()?;
            let other = &self.input.must[earlier];
            if !can_precede(
                self.input.before(other, &self.input.sink_payload)?,
                sink_level,
            ) {
                continue;
            }
            let shared = self.input.before(source, &other.payload)?;
            for level in sink_level..=depth(source.map.space()) {
                self.sink.ctx().check_tick()?;
                if !can_precede(shared, level) {
                    continue;
                }
                let old = &relations[current];
                let candidates = self.later_candidates(old, other, sink_level, level)?;
                let (latest, rest) =
                    self.last_source(candidates, old.clone().try_range()?, other)?;
                if latest.plain_is_empty() {
                    continue;
                }
                relations[current] = old.clone().try_intersect_range(rest)?;
                relations[earlier] = relations[earlier].clone().union_disjoint(latest);
            }
        }
        Ok(())
    }

    fn all_intermediate_sources(
        &self,
        must: &mut [Map],
        may: &mut [Map],
        source: &Source<T>,
        sink_level: usize,
        result: &mut Map,
    ) -> IslResult<()> {
        for (index, (must, may)) in must.iter_mut().zip(may).enumerate() {
            self.sink.ctx().check_tick()?;
            if must.plain_is_empty() && may.plain_is_empty() {
                continue;
            }
            let shared = self
                .input
                .before(&self.input.must[index], &source.payload)?;
            for level in sink_level..=depth(source.map.space()) {
                self.sink.ctx().check_tick()?;
                if !can_precede(shared, level) {
                    continue;
                }
                let later_may = self
                    .later_candidates(may, source, sink_level, level)?
                    .try_reverse_for_predicate()?;
                let later_must = self
                    .later_candidates(must, source, sink_level, level)?
                    .try_reverse_for_predicate()?;
                let sinks = later_must.clone().try_range()?;
                *result = result.clone().try_union(later_may)?.try_union(later_must)?;
                *may = may
                    .clone()
                    .union_disjoint(must.clone().try_intersect_range(sinks.clone())?);
                let overridden =
                    Map::try_from_domain_and_range(Set::universe(domain_space(must)), sinks)?;
                *must = must.clone().try_subtract(overridden)?;
            }
        }
        Ok(())
    }

    fn coscheduled_source(&self, old: &Map, source: &Source<T>, depth: usize) -> IslResult<Map> {
        let order = MapSpace::from_domain_and_range(domain_space(old), domain_space(&source.map));
        let equal = Map::from_basic_map(equal_prefix(order, depth)?);
        let writes = source
            .map
            .clone()
            .try_apply_range(self.sink.clone().try_reverse_for_predicate()?)?;
        let joint = equal.try_range_product(old.clone())?;
        let uncurried = space(&joint).uncurry().into_space();
        joint
            .try_reset_space(uncurried)?
            .try_intersect_domain_factor_range(writes)
    }

    fn handle_coscheduled(
        &self,
        must: &mut [Map],
        may: &mut [Map],
        possible: &mut [Map],
    ) -> IslResult<()> {
        let Some(coscheduled) = &self.input.coscheduled else {
            return Ok(());
        };
        for i in (0..must.len()).rev() {
            self.sink.ctx().check_tick()?;
            if must[i].plain_is_empty() {
                continue;
            }
            let source = &self.input.must[i];
            let mut moved = Map::empty(space(&must[i]));
            for (other, destination) in self.input.must[..i]
                .iter()
                .zip(&mut may[..i])
                .rev()
                .chain(self.input.may.iter().zip(possible.iter_mut()))
            {
                self.sink.ctx().check_tick()?;
                if !coscheduled(&source.payload, &other.payload)? {
                    continue;
                }
                let depth = self.input.before(source, &other.payload)? / 2;
                let joint = self.coscheduled_source(&must[i], other, depth)?;
                *destination = destination
                    .clone()
                    .try_union(joint.clone().try_domain_factor_range()?)?;
                moved = moved.try_union(joint.try_domain_factor_domain()?)?;
            }
            must[i] = must[i].clone().try_subtract(moved.clone())?;
            may[i] = may[i].clone().try_union(moved)?;
        }
        Ok(())
    }

    fn value_flow(
        &self,
        definite: &mut [DefiniteFlow],
        possible: &mut [Map],
        mut must_do: Set,
    ) -> IslResult<(Set, Set)> {
        let ctx = self.sink.ctx();
        // Process the innermost levels first. The remaining sinks are split
        // between those with no known source and those with only may sources.
        let mut may_do = Set::empty(must_do.set_space());
        for level in (1..=depth(self.sink.space())).rev() {
            ctx.check_tick()?;
            if must_do.plain_is_empty() && may_do.plain_is_empty() {
                break;
            }
            let mut must = Vec::with_capacity(definite.len());
            let mut may = Vec::with_capacity(definite.len());
            for result in definite.iter() {
                ctx.check_tick()?;
                let empty = Map::empty(space(&result.must));
                must.push(empty.clone());
                may.push(empty);
            }

            for (index, source) in self.input.must.iter().enumerate().rev() {
                ctx.check_tick()?;
                if !can_precede(self.input.before(source, &self.input.sink_payload)?, level) {
                    continue;
                }
                if !must_do.plain_is_empty() || !may_do.plain_is_empty() {
                    let candidates = self.candidates(source, level)?;
                    let (latest, rest) = self.last_source(candidates.clone(), must_do, source)?;
                    must[index] = must[index].clone().union_disjoint(latest);
                    must_do = rest;
                    self.intermediate_sources(&mut must, index, level)?;

                    let (latest, rest) = self.last_source(candidates, may_do, source)?;
                    may[index] = may[index].clone().union_disjoint(latest);
                    may_do = rest;
                    self.intermediate_sources(&mut may, index, level)?;
                } else {
                    self.intermediate_sources(&mut must, index, level)?;
                    self.intermediate_sources(&mut may, index, level)?;
                }
            }
            self.handle_coscheduled(&mut must, &mut may, possible)?;

            // May sources can reach still-unmatched sinks or intervene
            // between a definite source and its sink.
            for (source, result) in self.input.may.iter().zip(possible.iter_mut()) {
                ctx.check_tick()?;
                if !can_precede(self.input.before(source, &self.input.sink_payload)?, level) {
                    continue;
                }
                let candidates = self.candidates(source, level)?;
                let may_dep = candidates
                    .clone()
                    .try_intersect_domain(may_do.clone())?
                    .try_reverse_for_predicate()?;
                let must_dep = candidates
                    .try_intersect_domain(must_do.clone())?
                    .try_reverse_for_predicate()?;
                let found = must_dep.clone().try_range()?;
                *result = result.clone().try_union(may_dep)?.try_union(must_dep)?;
                must_do = must_do.try_subtract(found.clone())?;
                may_do = may_do.union_disjoint(found);
                self.all_intermediate_sources(&mut must, &mut may, source, level, result)?;
            }

            for (result, (must, may)) in definite.iter_mut().zip(must.into_iter().zip(may)) {
                ctx.check_tick()?;
                result.must = result.must.clone().union_disjoint(must);
                result.may = result.may.clone().union_disjoint(may);
            }
        }
        Ok((must_do, may_do))
    }
}
impl<T> Flow<T> {
    pub fn iter(&self) -> impl Iterator<Item = (Map, bool, &T)> {
        self.sources.iter().flat_map(|source| {
            source
                .must
                .iter()
                .map(|map| (map, true))
                .chain(std::iter::once((&source.may, false)))
                .filter(|(map, _)| !map.plain_is_empty())
                .map(|(map, must)| (map.clone(), must, &source.payload))
        })
    }
}
