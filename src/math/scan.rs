// Integer point scanning based on MIT-licensed isl_scan.c.

use super::integer::make_point;
use crate::int::Int;
use crate::math::raw_mat::RawMat;
use crate::math::tab::{Tab, TabLpResult, TabSnap};
use crate::math::{Tick, gbr, seq};
use crate::{BasicSet, IntoVal, LimitResult, Point, Set, UnionSet, Val};

enum Scan {
    Yield(Option<Point>),
    Count { total: Int, limit: Int },
}

impl Scan {
    fn add_count(&mut self, amount: &Int) -> bool {
        let Self::Count { total, limit } = self else {
            unreachable!("range counting requires a counter");
        };
        *total += amount;
        if !limit.is_zero() && *total >= *limit {
            total.clone_from(limit);
            return true;
        }
        false
    }

    fn point(&mut self, set: &BasicSet, sample: Vec<Int>) -> bool {
        match self {
            Self::Yield(slot) => {
                *slot = Some(make_point(set.space().clone(), sample));
                true
            }
            Self::Count { .. } => self.add_count(&Int::one()),
        }
    }
}

fn minimum(tab: &mut Tab, objective: &[Int], tick: &mut Tick<'_>) -> LimitResult<Option<Int>> {
    match tab.min(objective, &Int::one(), false, false, tick)? {
        TabLpResult::Optimal { numerator, .. } => Ok(Some(numerator)),
        TabLpResult::Empty => Ok(None),
        TabLpResult::Unbounded => unreachable!("bounded scan direction"),
    }
}

struct Level {
    min: Int,
    max: Int,
    snapshot: TabSnap,
}

enum Scanner {
    Singleton,
    Search(Box<Search>),
}
struct Search {
    tab: Tab,
    basis: RawMat,
    levels: Vec<Level>,
    descend: bool,
}
impl Scanner {
    fn new(set: &BasicSet, tick: &mut Tick<'_>) -> Result<Option<Self>, crate::ScanError> {
        tick()?;
        if set.is_explicit_empty() {
            return Ok(None);
        }
        let data = set.core.data();
        let dim = data.layout().variable_width();
        if dim == 0 {
            return if set.is_empty()? {
                Ok(None)
            } else {
                Ok(Some(Self::Singleton))
            };
        }

        let mut tab = Tab::from_basic_map(data, false, tick)?;
        if tab.empty {
            return Ok(None);
        }
        // GBR assumes bounded objectives in every basis direction, including parameters.
        if !Tab::from_recession_cone(data, false, tick)?.cone_is_bounded(tick)? {
            return if set.is_empty()? {
                Ok(None)
            } else {
                Err(crate::ScanError::Unbounded)
            };
        }
        tab.extend_cons(dim + 1);
        tab.basis = Some(RawMat::identity(1 + dim));
        gbr::compute_reduced_basis(&mut tab, set.ctx().gbr_only_first(), tick)?;

        let basis = tab.basis.take().expect("scan basis");
        Ok(Some(Self::Search(Box::new(Search {
            tab,
            basis,
            levels: Vec::with_capacity(dim),
            descend: true,
        }))))
    }
    fn advance(
        &mut self,
        set: &BasicSet,
        scan: &mut Scan,
        tick: &mut Tick<'_>,
    ) -> LimitResult<bool> {
        let Self::Search(search) = self else {
            let stop = scan.point(set, vec![Int::one()]);
            tick()?;
            return Ok(stop);
        };
        let Search {
            tab,
            basis,
            levels,
            descend,
        } = search.as_mut();
        let dim = set.core.data().layout().variable_width();
        loop {
            tick()?;
            if *descend {
                let objective = basis.row_mut(1 + levels.len());
                if let Some(min) = minimum(tab, objective, tick)? {
                    seq::neg(&mut objective[1..]);
                    let max = minimum(tab, objective, tick)?;
                    seq::neg(&mut objective[1..]);
                    if let Some(max) = max {
                        levels.push(Level {
                            min,
                            max: -max,
                            snapshot: tab.snap(),
                        });
                    } else {
                        panic!("scan bounds disagree on feasibility");
                    }
                } else if let Some(parent) = levels.last_mut() {
                    tab.rollback(parent.snapshot, tick)?;
                    parent.min += &Int::one();
                } else {
                    return Ok(false);
                }
            }
            let depth = levels.len();
            let leaf = depth == dim;
            let level = levels.last_mut().expect("active scan level");
            let exhausted = level.min > level.max;
            if exhausted || (leaf && matches!(scan, Scan::Count { .. })) {
                if !exhausted {
                    let mut count = &level.max - &level.min;
                    count += &Int::one();
                    if scan.add_count(&count) {
                        return Ok(true);
                    }
                }
                levels.pop();
                let Some(parent) = levels.last_mut() else {
                    return Ok(false);
                };
                tab.rollback(parent.snapshot, tick)?;
                parent.min += &Int::one();
                *descend = false;
                continue;
            }

            let objective = basis.row_mut(depth);
            objective[0] = -&level.min;
            tab.add_valid_eq(objective, tick)?;
            objective[0] = Int::zero();
            *descend = !leaf;
            if leaf {
                let stop = scan.point(set, tab.extract_integer_sample());
                tick()?;
                tab.rollback(level.snapshot, tick)?;
                level.min += &Int::one();
                if stop {
                    return Ok(true);
                }
            }
        }
    }
}
/// Resumable enumeration of distinct integer points. An error ends the scan.
pub struct Points {
    parts: std::collections::VecDeque<(BasicSet, Scanner)>,
}
impl Iterator for Points {
    type Item = LimitResult<Point>;
    fn next(&mut self) -> Option<Self::Item> {
        while let Some((part, scanner)) = self.parts.front_mut() {
            let mut scan = Scan::Yield(None);
            if let Err(e) = scanner.advance(part, &mut scan, &mut || part.ctx().check_tick()) {
                self.parts.clear();
                return Some(Err(e));
            }
            let Scan::Yield(point) = scan else {
                unreachable!()
            };
            if point.is_none() || matches!(scanner, Scanner::Singleton) {
                self.parts.pop_front();
            }
            if let Some(point) = point {
                return Some(Ok(point));
            }
        }
        None
    }
}
impl BasicSet {
    /// # Errors
    /// Returns an error for an unbounded set or interruption.
    #[track_caller]
    pub fn points(&self) -> Result<Points, crate::ScanError> {
        Set::from_basic_set(self.clone()).points()
    }
}
impl Set {
    /// Check boundedness of every component before yielding any points.
    /// # Errors
    /// Returns an error for an unbounded set or interruption.
    #[track_caller]
    pub fn points(&self) -> Result<Points, crate::ScanError> {
        self.ctx().check_tick()?;
        let disjoint = self.clone().make_disjoint()?.compute_divs()?;
        let mut parts = std::collections::VecDeque::new();
        for part in disjoint.basic_sets() {
            if let Some(scanner) = Scanner::new(&part, &mut || self.ctx().check_tick())? {
                parts.push_back((part, scanner));
            }
        }
        Ok(Points { parts })
    }
}
impl Set {
    fn scan_points(&self, scan: &mut Scan) -> Result<(), crate::ScanError> {
        let tick = &mut || self.ctx().check_tick();
        // Check every component for boundedness before stopping at a finite limit.
        for (part, mut scanner) in self.points()?.parts {
            if scanner.advance(&part, scan, tick)? {
                break;
            }
        }
        Ok(())
    }
}

macro_rules! limited_count {
    () => {
        /// Count all distinct integer points.
        ///
        /// # Errors
        ///
        /// Returns an error for an unbounded set or interruption.
        #[track_caller]
        pub fn count_val(&self) -> Result<Val, crate::ScanError> {
            self.count_upto(0)
        }
    };
}

impl Set {
    limited_count!();

    /// Count distinct integer points up to a limit. Zero means unlimited.
    ///
    /// # Errors
    ///
    /// Returns an error for an unbounded scan or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the limit is negative, non-integral or from another context.
    #[track_caller]
    pub fn count_upto(&self, max: impl IntoVal) -> Result<Val, crate::ScanError> {
        let max = max.into_val(self.ctx());
        assert!(
            max.is_integer() && !max.is_negative(),
            "point count limit must be a nonnegative integer"
        );
        let mut scan = Scan::Count {
            total: Int::zero(),
            limit: max.into_integer(),
        };
        self.scan_points(&mut scan)?;
        let Scan::Count { total, .. } = scan else {
            unreachable!("counter mode")
        };
        Ok(Val::from_integer(self.ctx(), total))
    }
}

impl BasicSet {
    limited_count!();

    /// Count distinct integer points up to a limit. Zero means unlimited.
    ///
    /// # Errors
    ///
    /// Returns an error for an unbounded scan or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the limit is negative, non-integral or from another context.
    #[track_caller]
    pub fn count_upto(&self, max: impl IntoVal) -> Result<Val, crate::ScanError> {
        let max = max.into_val(self.ctx());
        Set::from_basic_set(self.clone()).count_upto(max)
    }
}

impl UnionSet {
    /// Count the distinct integer points across all member spaces.
    ///
    /// # Errors
    ///
    /// Returns an error for an unbounded member or interruption.
    #[track_caller]
    pub fn count_val(&self) -> Result<Val, crate::ScanError> {
        self.ctx().check_tick()?;
        let mut total = Int::zero();
        for set in self.entries() {
            total += &set.count_val()?.into_integer();
        }
        Ok(Val::from_integer(self.ctx(), total))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, SetDim, SetSpace};

    #[test]
    fn huge_box_prefix_is_lazy() {
        let ctx = Context::new();
        let set = ctx
            .read_set("{ [i,j] : 0 <= i < 100000 and 0 <= j < 100000 }")
            .unwrap();
        let prefix = ctx
            .with_max_operations(10000, |_| {
                set.points()?
                    .take(5)
                    .collect::<LimitResult<Vec<_>>>()
                    .map_err(crate::ScanError::from)
            })
            .unwrap();
        assert_eq!(prefix.len(), 5);
        assert!(
            prefix
                .windows(2)
                .all(|pair| pair[0].rational_coordinates() != pair[1].rational_coordinates())
        );
        let mut points = set.points().unwrap();
        ctx.cancel_token().cancel();
        assert!(matches!(
            points.next(),
            Some(Err(crate::LimitError::Aborted))
        ));
        assert!(points.next().is_none());
    }

    #[test]
    fn scan_zero_dimensional_sets() {
        let ctx = Context::new();
        for space in [ctx.set_space(0, 0).into_space(), ctx.params_space(0)] {
            let typed = SetSpace::try_from_space(space.clone()).unwrap();
            let empty = BasicSet::empty(typed.clone());
            assert_eq!(empty.count_val().unwrap(), ctx.val(0));
            assert!(empty.points().unwrap().next().is_none());

            let universe = BasicSet::universe(typed);
            assert_eq!(universe.count_val().unwrap(), ctx.val(1));
            let mut count = 0;
            for point in universe.points().unwrap() {
                let point = point.unwrap();
                assert_eq!(point.space(), &space);
                assert_eq!(point.denominator(), Some(ctx.val(1)));
                count += 1;
            }
            assert_eq!(count, 1);
        }
    }

    #[test]
    fn scan_observes_cancellation_from_its_callback() {
        let ctx = Context::new();
        let space = ctx.set_space(0, 1);
        let interval = BasicSet::universe(space)
            .lower_bound_si(SetDim::Set, 0, 0)
            .unwrap()
            .upper_bound_si(SetDim::Set, 0, 10);
        let token = ctx.cancel_token();
        let mut points = interval.unwrap().points().unwrap();
        points.next().unwrap().unwrap();
        token.cancel();
        assert!(matches!(
            points.next(),
            Some(Err(crate::LimitError::Aborted))
        ));
    }
}
