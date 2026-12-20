//! Arithmetic and domain operations for piecewise affine expressions.

use super::{
    Aff, IslError, IslResult, LocalSpace, Map, MapSpace, MultiAff, MultiPwAff, PwAff, PwMultiAff,
    Set, SetDim, SetSpace, Space, SpaceDim, SpaceTuple, Val, check_named_alignment, domains_match,
    expression_domain_space, multi_result_tuple, scalar_expression_space,
    set_universe_for_expression_domain,
};
use crate::math::subtract::operation;
use crate::template::union::UnionGroupEntry;
use crate::{ConstraintKind, IntoVal, Point};

fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

fn set_space(space: &Space) -> SetSpace {
    SetSpace::try_from_space(space.clone()).expect("set-shaped space")
}

macro_rules! binary {
    ($name:ident, $fallible:ident, $arg:ty, $result:ty, |$this:ident, $other:ident| $body:block) => {
        operation!($name, $fallible, $result, other: $arg);

        #[doc = concat!("Compute `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn $fallible(self, other: $arg) -> IslResult<$result> {
            self.ctx().assert_same(other.ctx());
            self.ctx().check_tick()?;
            let $this = self;
            let $other = other;
            $body
        }
    };
}

macro_rules! unary {
    ($name:ident, $fallible:ident, $result:ty, |$this:ident| $body:block) => {
        operation!($name, $fallible, $result);

        #[doc = concat!("Compute `", stringify!($name), "`.")]
        ///
        /// # Errors
        ///
        /// Returns an error for invalid spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the expression contains an invalid internal domain.
        pub fn $fallible(self) -> IslResult<$result> {
            self.ctx().check_tick()?;
            let $this = self;
            $body
        }
    };
}

macro_rules! scalar_operation {
    ($name:ident, $fallible:ident, |$this:ident, $val:ident| $body:block) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the scalar is invalid or the context interrupts the computation.
        #[must_use]
        pub fn $name(self, value: impl IntoVal) -> Self {
            self.$fallible(value)
                .expect(concat!(stringify!($name), " failed"))
        }

        #[doc = concat!("Apply `", stringify!($name), "` to the expression.")]
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid scalar or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the scalar belongs to a different context.
        pub fn $fallible(self, value: impl IntoVal) -> IslResult<Self> {
            let $val = value.into_val(self.ctx());
            self.ctx().check_tick()?;
            let $this = self;
            $body
        }
    };
}

mod union;

fn restrict(domain: Set, context: Set, params: bool) -> IslResult<Set> {
    if params {
        domain.try_intersect_params(context)
    } else {
        domain.try_intersect(context)
    }
}

fn compare_affines(a: &Aff, b: &Aff) -> std::cmp::Ordering {
    use crate::math::seq;

    let compare = |(a_den, a_num): (&crate::int::Int, &[_]),
                   (b_den, b_num): (&crate::int::Int, &[_])| {
        seq::last_non_zero(a_num)
            .cmp(&seq::last_non_zero(b_num))
            .then_with(|| a_den.cmp(b_den))
            .then_with(|| seq::cmp(a_num, b_num))
    };
    a.local_space()
        .cmp_divisions(b.local_space())
        .then_with(|| match (a.finite_parts(), b.finite_parts()) {
            (Some(a), Some(b)) => compare(a, b),
            (Some(_), None) => std::cmp::Ordering::Greater,
            (None, Some(_)) => std::cmp::Ordering::Less,
            (None, None) => std::cmp::Ordering::Equal,
        })
}

fn compare_multi_affines(a: &MultiAff, b: &MultiAff) -> std::cmp::Ordering {
    a.iter()
        .zip(b.iter())
        .map(|(left, right)| compare_affines(left, right))
        .find(|order| !order.is_eq())
        .unwrap_or(std::cmp::Ordering::Equal)
}

fn sort_unique<T>(
    pieces: impl Iterator<Item = (Set, T)>,
    compare: impl Fn(&T, &T) -> std::cmp::Ordering,
    equal: impl Fn(&T, &T) -> bool,
) -> IslResult<Vec<(Set, T)>> {
    let mut pieces: Vec<_> = pieces.collect();
    pieces.sort_by(|(_, a), (_, b)| compare(a, b));
    for i in (1..pieces.len()).rev() {
        pieces[i].0.ctx().check_tick()?;
        if equal(&pieces[i - 1].1, &pieces[i].1) {
            let (domain, _) = pieces.remove(i);
            pieces[i - 1].0 = pieces[i - 1].0.clone().try_union(domain)?;
        }
    }
    Ok(pieces)
}

fn update_lex_cells(
    left: &mut Set,
    left_original: &Set,
    right: &mut Set,
    right_original: &Set,
    better: Set,
) -> IslResult<()> {
    let left_winning = left.clone().try_subtract(better.clone())?;
    let left_outside = left
        .clone()
        .try_intersect(better.clone())?
        .try_subtract(right_original.clone())?;
    let right_winning = right.clone().try_intersect(better.clone())?;
    let right_outside = right
        .clone()
        .try_subtract(better)?
        .try_subtract(left_original.clone())?;
    *left = left_winning.try_union(left_outside)?;
    *right = right_winning.try_union(right_outside)?;
    Ok(())
}

macro_rules! piecewise_algebra {
    ($base:ty, $empty:expr, $compare:expr) => {
        fn map_pieces(self, mut f: impl FnMut($base) -> IslResult<$base>) -> IslResult<Self> {
            let mut result = $empty(self.space().clone());
            for (domain, value) in self.into_pieces() {
                result.ctx().check_tick()?;
                result = result.add_piece(domain, f(value)?);
            }
            Ok(result)
        }

        unary!(coalesce, try_coalesce, Self, |value| {
            let mut result = $empty(value.space().clone());
            let pieces = sort_unique(value.into_pieces(), $compare, <$base>::plain_is_equal)?;
            for (domain, value) in pieces {
                let domain = domain.try_coalesce()?;
                result = result.add_piece(domain, value);
            }
            Ok(result)
        });

        fn align_pieces(left: Self, right: Self) -> IslResult<(Self, Self)> {
            check_named_alignment(left.space(), right.space())?;
            let left = left.align_params(right.space());
            let right = right.align_params(left.space());
            if left.space() != right.space() {
                return Err(invalid("piecewise expression spaces differ"));
            }
            Ok((left, right))
        }

        fn with_domain(self, domain: Set, params: bool, remove: bool) -> IslResult<Self> {
            check_named_alignment(self.space(), domain.space())?;
            let value = self.align_params(domain.space());
            let domain = domain.align_params_to(value.space());
            if !params && !domains_match(value.space(), domain.space()) {
                return Err(invalid("piecewise expression domain space differs"));
            }
            let mut result = $empty(value.space().clone());
            for (piece, item) in value.into_pieces() {
                result.ctx().check_tick()?;
                let piece = if remove {
                    piece.try_subtract(domain.clone())?
                } else {
                    restrict(piece, domain.clone(), params)?
                };
                if !piece.try_is_empty()? {
                    result = result.add_piece(piece, item);
                }
            }
            Ok(result)
        }

        fn gist_pieces(self, context: Set, params: bool) -> IslResult<Self> {
            check_named_alignment(self.space(), context.space())?;
            let aligned = self.align_params(context.space());
            let context = context.align_params_to(aligned.space());
            if params {
                if !context.space().is_params() {
                    return Err(invalid("expecting parameter domain"));
                }
            } else if !domains_match(aligned.space(), context.space()) {
                return Err(invalid("piecewise expression domain space differs"));
            }
            let mut sorted = Vec::with_capacity(aligned.len());
            for pair in aligned.pieces() {
                aligned.ctx().check_tick()?;
                sorted.push(pair);
            }
            sorted.sort_by(|(_, a), (_, b)| $compare(a, b));
            let mut pieces: Vec<(Set, $base)> = Vec::new();
            for (domain, value) in sorted {
                aligned.ctx().check_tick()?;
                if let Some((prior, previous)) = pieces.last_mut()
                    && previous.plain_is_equal(&value)
                {
                    *prior = prior.clone().try_union(domain)?;
                } else {
                    pieces.push((domain, value));
                }
            }
            if context.plain_is_universe() || pieces.is_empty() {
                return Ok(pieces
                    .into_iter()
                    .fold($empty(aligned.space().clone()), |pw, (domain, value)| {
                        pw.add_piece(domain, value)
                    }));
            }
            let mut result = $empty(aligned.space().clone());
            let context = context.try_compute_divs()?;
            for (domain, value) in pieces {
                result.ctx().check_tick()?;
                let intersection = restrict(domain.clone(), context.clone(), params)?;
                if intersection.try_is_empty()? {
                    continue;
                }
                let domain = if params {
                    domain.try_gist_params(context.clone())?
                } else {
                    domain.try_gist(context.clone())?
                };
                let value = value.try_gist(intersection)?;
                result = result.add_piece(domain, value);
            }
            Ok(result)
        }

        fn zip_pieces(
            self,
            other: Self,
            union: bool,
            mut combine: impl FnMut(Self, Set, $base, $base) -> IslResult<Self>,
        ) -> IslResult<Self> {
            let (left, right) = Self::align_pieces(self, other)?;
            let mut result = $empty(left.space().clone());
            for (domain, value) in left.pieces() {
                for (other_domain, other_value) in right.pieces() {
                    result.ctx().check_tick()?;
                    let shared = domain.clone().try_intersect(other_domain)?;
                    if !shared.try_is_empty()? {
                        result = combine(result, shared, value.clone(), other_value)?;
                    }
                }
            }
            if union {
                let left_domain = left.domain();
                let right_domain = right.domain();
                for (pieces, exclude) in [(left, right_domain), (right, left_domain)] {
                    for (domain, value) in pieces.into_pieces() {
                        result.ctx().check_tick()?;
                        let domain = domain.try_subtract(exclude.clone())?;
                        result = result.add_piece(domain, value);
                    }
                }
            }
            Ok(result)
        }

        unary!(params, try_params, Set, |value| {
            value.domain().try_params()
        });

        binary!(
            intersect_params,
            try_intersect_params,
            Set,
            Self,
            |value, context| { value.with_domain(context, true, false) }
        );

        binary!(
            subtract_domain,
            try_subtract_domain,
            Set,
            Self,
            |value, context| { value.with_domain(context, false, true) }
        );

        binary!(gist, try_gist, Set, Self, |value, context| {
            value.gist_pieces(context, false)
        });

        binary!(gist_params, try_gist_params, Set, Self, |value, context| {
            value.gist_pieces(context, true)
        });

        /// Negate every piece.
        #[must_use]
        #[allow(clippy::should_implement_trait)]
        pub fn neg(self) -> Self {
            let result = $empty(self.space().clone());
            self.into_pieces().fold(result, |pw, (domain, value)| {
                pw.add_piece(domain, value.neg())
            })
        }

        scalar_operation!(scale_val, try_scale_val, |pw, value| {
            if !value.is_finite() {
                return Err(invalid("scale factor must be rational"));
            }
            pw.map_pieces(|piece| piece.try_scale_val(&value))
        });

        scalar_operation!(scale_down_val, try_scale_down_val, |pw, value| {
            if !value.is_finite() || !value.is_positive() {
                return Err(invalid("scale divisor must be positive and rational"));
            }
            pw.map_pieces(|piece| piece.try_scale_down_val(&value))
        });

        binary!(add, try_add, Self, Self, |left, right| {
            left.zip_pieces(right, false, |pw, domain, a, b| {
                Ok(pw.add_piece(domain, a.try_add(b)?))
            })
        });

        binary!(sub, try_sub, Self, Self, |left, right| {
            left.zip_pieces(right, false, |pw, domain, a, b| {
                Ok(pw.add_piece(domain, a.try_sub(b)?))
            })
        });

        binary!(union_add, try_union_add, Self, Self, |left, right| {
            left.zip_pieces(right, true, |pw, domain, a, b| {
                Ok(pw.add_piece(domain, a.try_add(b)?))
            })
        });
    };
}

macro_rules! extrema {
    ($name:ident, $fallible:ident, $order:ident, $union:literal) => {
        binary!($name, $fallible, Self, Self, |left, right| {
            left.zip_pieces(right, $union, |pw, domain, a, b| {
                let select = a.clone().$order(b.clone())?;
                let first = domain.clone().try_intersect(select.clone())?;
                let second = domain.try_subtract(select)?;
                Ok(pw.add_piece(first, a).add_piece(second, b))
            })
        });
    };
}

#[derive(Clone, Copy)]
enum ScalarTest {
    Zero,
    Nonzero,
    Nonnegative,
    Positive,
}

impl ScalarTest {
    fn select(self, domain: Set, value: Aff) -> IslResult<Set> {
        if value.is_nan() {
            return Ok(Set::empty(set_space(domain.space())));
        }
        let rational = domain.basic_sets().any(|part| part.is_rational());
        let kind = match self {
            Self::Zero | Self::Nonzero => ConstraintKind::Equality,
            Self::Nonnegative | Self::Positive => ConstraintKind::Inequality,
        };
        let strict = matches!(self, Self::Positive);
        if strict && rational {
            return Err(IslError::Unsupported(
                "positive locus on a rational domain".into(),
            ));
        }
        let locus = Set::from_basic_set(value.try_relation(kind, strict, rational)?);
        if matches!(self, Self::Nonzero) {
            domain.try_subtract(locus)
        } else {
            domain.try_intersect(locus)
        }
    }
}

#[derive(Clone, Copy)]
enum ScalarOrder {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl ScalarOrder {
    fn select(self, domain: Set, left: Aff, right: Aff) -> IslResult<Set> {
        let value = if matches!(self, Self::Less | Self::LessEqual) {
            right.try_sub(left)?
        } else {
            left.try_sub(right)?
        };
        match self {
            Self::Equal => ScalarTest::Zero.select(domain, value),
            Self::LessEqual | Self::GreaterEqual => ScalarTest::Nonnegative.select(domain, value),
            Self::Less | Self::Greater => {
                ScalarTest::Nonnegative.select(domain, value.try_add_constant_val(-1)?)
            }
            Self::NotEqual => {
                let positive = ScalarTest::Nonnegative
                    .select(domain.clone(), value.clone().try_add_constant_val(-1)?)?;
                let negative = ScalarTest::Nonnegative
                    .select(domain, value.neg().try_add_constant_val(-1)?)?;
                positive.try_union(negative)
            }
        }
    }
}

macro_rules! comparison {
    ($name:ident, $fallible:ident, $order:ident, $result:ty, $method:ident) => {
        binary!($name, $fallible, Self, $result, |left, right| {
            left.$method(right, ScalarOrder::$order)
        });
    };
}

impl PwAff {
    piecewise_algebra!(Aff, Self::empty_in_space, compare_affines);

    /// Construct an expression with a single piece.
    ///
    /// # Panics
    ///
    /// Panics if the spaces are incompatible or the context interrupts the operation.
    #[must_use]
    pub fn from_piece(domain: Set, value: Aff) -> Self {
        Self::try_from_piece(domain, value).expect("invalid affine piece")
    }

    /// Construct an expression with a single piece.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_from_piece(domain: Set, value: Aff) -> IslResult<Self> {
        domain.ctx().assert_same(value.ctx());
        domain.ctx().check_tick()?;
        if domain.space() != value.local_space().space() {
            return Err(invalid("affine piece has a different domain space"));
        }
        Ok(Self::empty(set_space(domain.space())).add_piece(domain, value))
    }

    /// Construct an affine constant restricted to a domain.
    ///
    /// # Panics
    ///
    /// Panics if the scalar is invalid or the context interrupts the operation.
    #[must_use]
    pub fn val_on_domain(domain: Set, value: impl IntoVal) -> Self {
        let affine = Aff::val_on_domain(LocalSpace::from(domain.space().clone()), value);
        Self::from_piece(domain, affine)
    }

    /// Construct a coordinate function on a local domain.
    ///
    /// # Panics
    ///
    /// Panics if the local domain or coordinate is invalid.
    #[must_use]
    pub fn var_on_domain(local: LocalSpace, dim: SetDim, position: usize) -> Self {
        Self::from_aff(Aff::var_on_domain(local, dim, position))
    }

    /// Construct a NaN expression on a local domain.
    ///
    /// # Panics
    ///
    /// Panics if the local domain is invalid.
    #[must_use]
    pub fn nan_on_domain(local: LocalSpace) -> Self {
        Self::from_aff(Aff::nan_on_domain(local))
    }

    /// Whether every piece is constant.
    #[must_use]
    pub fn is_cst(&self) -> bool {
        self.pieces().all(|(_, value)| value.is_cst())
    }

    /// Evaluate the expression at a point.
    ///
    /// # Panics
    ///
    /// Panics if the spaces differ or the context interrupts evaluation.
    #[must_use]
    pub fn eval(&self, point: &Point) -> Val {
        self.try_eval(point)
            .expect("piecewise affine evaluation failed")
    }

    /// Evaluate the expression at a point.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_eval(&self, point: &Point) -> IslResult<Val> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        check_named_alignment(self.domain_space(), point.space())?;
        let value = self.clone().align_params(point.space());
        if value.domain_space() != point.space() {
            return Err(invalid("point and piecewise affine domain spaces differ"));
        }
        if point.is_void() {
            return Ok(self.ctx().val_nan());
        }
        for (domain, value) in value.pieces() {
            if domain.try_contains_point(point)? {
                return value.try_eval(point);
            }
        }
        Ok(self.ctx().val_nan())
    }

    binary!(
        intersect_domain,
        try_intersect_domain,
        Set,
        Self,
        |value, context| {
            let params = context.space().is_params();
            value.with_domain(context, params, false)
        }
    );

    unary!(floor, try_floor, Self, |value| {
        value.map_pieces(Aff::try_floor)
    });
    unary!(ceil, try_ceil, Self, |value| {
        value.map_pieces(Aff::try_ceil)
    });

    scalar_operation!(mod_val, try_mod_val, |pw, value| {
        if !value.is_integer() || !value.is_positive() {
            return Err(invalid("modulus must be a positive integer"));
        }
        pw.map_pieces(|piece| piece.try_mod_val(&value))
    });

    scalar_operation!(add_constant_val, try_add_constant_val, |pw, value| {
        if !value.is_finite() && !value.is_nan() {
            return Err(invalid("constant must be rational"));
        }
        pw.map_pieces(|piece| piece.try_add_constant_val(&value))
    });

    binary!(min, try_min, Self, Self, |left, right| {
        left.min_or_max(right, Aff::try_le_set)
    });

    binary!(max, try_max, Self, Self, |left, right| {
        left.min_or_max(right, Aff::try_ge_set)
    });

    fn min_or_max(
        self,
        other: Self,
        compare: impl Fn(Aff, Aff) -> IslResult<Set>,
    ) -> IslResult<Self> {
        let (left, right) = Self::align_pieces(self, other)?;
        if left.involves_nan() || right.involves_nan() {
            let domain = left.domain().try_intersect(right.domain())?;
            let nan = Aff::nan_on_domain(LocalSpace::from(domain.space().clone()));
            return Ok(Self::empty_in_space(left.space().clone()).add_piece(domain, nan));
        }
        left.zip_pieces(right, false, |pw, domain, a, b| {
            let select = compare(a.clone(), b.clone())?;
            let first = domain.clone().try_intersect(select.clone())?;
            let second = domain.try_subtract(select)?;
            Ok(pw.add_piece(first, a).add_piece(second, b))
        })
    }
    extrema!(union_min, try_union_min, try_le_set, true);
    extrema!(union_max, try_union_max, try_ge_set, true);

    /// Select the first expression where this condition is nonzero.
    ///
    /// # Panics
    ///
    /// Panics if spaces differ or the context interrupts the operation.
    #[must_use]
    pub fn cond(self, on_true: Self, on_false: Self) -> Self {
        self.try_cond(on_true, on_false)
            .expect("invalid conditional expression")
    }

    /// Select the first expression where this condition is nonzero.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_cond(self, on_true: Self, on_false: Self) -> IslResult<Self> {
        self.ctx().assert_same(on_true.ctx());
        self.ctx().assert_same(on_false.ctx());
        self.ctx().check_tick()?;
        if self.involves_nan() {
            return Ok(Self::nan_on_domain(LocalSpace::from(
                self.domain_space().clone(),
            )));
        }
        let (on_true, on_false) = Self::align_pieces(on_true, on_false)?;
        let nonzero = self.clone().try_non_zero_set()?;
        let zero = self.try_zero_set()?;
        on_true
            .try_intersect_domain(nonzero)?
            .try_add_disjoint(on_false.try_intersect_domain(zero)?)
    }

    fn sign_set(self, condition: ScalarTest) -> IslResult<Set> {
        let mut result = Set::empty(set_space(self.domain_space()));
        for (domain, value) in self.into_pieces() {
            result.ctx().check_tick()?;
            result = result.try_union(condition.select(domain, value)?)?;
        }
        Ok(result)
    }

    unary!(pos_set, try_pos_set, Set, |pw| {
        pw.sign_set(ScalarTest::Positive)
    });
    unary!(nonneg_set, try_nonneg_set, Set, |pw| {
        pw.sign_set(ScalarTest::Nonnegative)
    });
    unary!(zero_set, try_zero_set, Set, |pw| {
        pw.sign_set(ScalarTest::Zero)
    });
    unary!(non_zero_set, try_non_zero_set, Set, |pw| {
        pw.sign_set(ScalarTest::Nonzero)
    });

    fn compare_set(self, other: Self, compare: ScalarOrder) -> IslResult<Set> {
        check_named_alignment(self.space(), other.space())?;
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        if left.domain_space() != right.domain_space() {
            return Err(invalid("comparison domains differ"));
        }
        let mut result = Set::empty(set_space(left.domain_space()));
        for (domain, value) in left.pieces() {
            for (other_domain, other_value) in right.pieces() {
                result.ctx().check_tick()?;
                let common = domain.clone().try_intersect(other_domain)?;
                result = result.try_union(compare.select(common, value.clone(), other_value)?)?;
            }
        }
        Ok(result)
    }

    fn compare_map(self, other: Self, compare: ScalarOrder) -> IslResult<Map> {
        check_named_alignment(self.space(), other.space())?;
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        let left_space = set_space(left.domain_space());
        let right_space = set_space(right.domain_space());
        if !left_space.is_proper_set() || !right_space.is_proper_set() {
            return Err(invalid("comparison requires proper set domains"));
        }
        let space = MapSpace::from_domain_and_range(left_space.clone(), right_space.clone());
        let wrapped = space.clone().wrap();
        let a = projection(wrapped.clone(), left_space, 0)?;
        let offset = left.domain_space().dim(SpaceDim::Set).unwrap_or(0);
        let b = projection(wrapped, right_space, offset)?;
        left.try_pullback_multi_aff(a)?
            .compare_set(right.try_pullback_multi_aff(b)?, compare)?
            .try_unwrap()
    }

    comparison!(eq_set, try_eq_set, Equal, Set, compare_set);
    comparison!(ne_set, try_ne_set, NotEqual, Set, compare_set);
    comparison!(le_set, try_le_set, LessEqual, Set, compare_set);
    comparison!(lt_set, try_lt_set, Less, Set, compare_set);
    comparison!(ge_set, try_ge_set, GreaterEqual, Set, compare_set);
    comparison!(gt_set, try_gt_set, Greater, Set, compare_set);

    comparison!(eq_map, try_eq_map, Equal, Map, compare_map);
    comparison!(le_map, try_le_map, LessEqual, Map, compare_map);
    comparison!(lt_map, try_lt_map, Less, Map, compare_map);
    comparison!(ge_map, try_ge_map, GreaterEqual, Map, compare_map);
    comparison!(gt_map, try_gt_map, Greater, Map, compare_map);

    binary!(
        pullback_multi_aff,
        try_pullback_multi_aff,
        MultiAff,
        Self,
        |outer, inner| {
            let value = PwMultiAff::from_pw_aff(outer).try_pullback_multi_aff(inner)?;
            Ok(Self::scalar_component(value, 0, true))
        }
    );

    binary!(
        pullback_pw_multi_aff,
        try_pullback_pw_multi_aff,
        PwMultiAff,
        Self,
        |outer, inner| {
            let value = PwMultiAff::from_pw_aff(outer).try_pullback_pw_multi_aff(inner)?;
            Ok(Self::scalar_component(value, 0, true))
        }
    );

    binary!(
        pullback_multi_pw_aff,
        try_pullback_multi_pw_aff,
        MultiPwAff,
        Self,
        |outer, inner| {
            outer.try_pullback_pw_multi_aff(PwMultiAff::try_from_multi_pw_aff(inner)?)
        }
    );

    fn scalar_component(value: PwMultiAff, position: usize, preserve_space: bool) -> Self {
        let space = if preserve_space {
            value.space().clone()
        } else {
            scalar_expression_space(value.domain_space())
        };
        value
            .into_pieces()
            .fold(Self::empty_in_space(space), |pw, (domain, affine)| {
                pw.add_piece(domain, affine.at(position).clone())
            })
    }
}

fn projection(domain: SetSpace, range: SetSpace, start: usize) -> IslResult<MultiAff> {
    let n = range.as_space().dim(SpaceDim::Set).unwrap_or(0);
    let space = MapSpace::from_domain_and_range(domain.clone(), range);
    let local = LocalSpace::from(domain.into_space());
    let elements = (start..start + n)
        .map(|position| Aff::try_var_on_domain(local.clone(), SetDim::Set, position))
        .collect::<IslResult<_>>()?;
    Ok(MultiAff::new(space, elements))
}

impl Set {
    unary!(indicator_function, try_indicator_function, PwAff, |set| {
        let complement = set.clone().try_complement()?;
        let local = LocalSpace::from(set.space().clone());
        Ok(PwAff::empty(set_space(set.space()))
            .add_piece(set, Aff::val_on_domain(local.clone(), 1))
            .add_piece(complement, Aff::val_on_domain(local, 0)))
    });
}

fn empty_multi(space: Space) -> PwMultiAff {
    PwMultiAff::empty_in_space(space, None)
}

impl PwMultiAff {
    piecewise_algebra!(MultiAff, empty_multi, compare_multi_affines);

    /// Construct a piecewise mapping from a single domain and mapping.
    ///
    /// # Panics
    ///
    /// Panics if the spaces are incompatible or the context interrupts the operation.
    #[must_use]
    pub fn from_piece(domain: Set, value: MultiAff) -> Self {
        Self::try_from_piece(domain, value).expect("invalid multi-affine piece")
    }

    /// Construct a piecewise mapping from a single domain and mapping.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_from_piece(domain: Set, value: MultiAff) -> IslResult<Self> {
        domain.ctx().assert_same(value.ctx());
        domain.ctx().check_tick()?;
        if !domains_match(value.space(), domain.space()) {
            return Err(invalid("multi-affine piece has a different domain space"));
        }
        Ok(empty_multi(value.space().clone()).add_piece(domain, value))
    }

    /// Construct the zero mapping.
    ///
    /// # Panics
    ///
    /// Panics if the space is invalid.
    #[must_use]
    pub fn zero(space: Space) -> Self {
        Self::from_multi_aff(MultiAff::zero(space))
    }

    /// Construct the identity mapping.
    ///
    /// # Panics
    ///
    /// Panics if the map tuples differ.
    #[must_use]
    pub fn identity(space: MapSpace) -> Self {
        Self::from_multi_aff(MultiAff::identity(space))
    }

    /// Promote a scalar expression to a tuple-valued mapping.
    #[must_use]
    pub fn from_pw_aff(value: PwAff) -> Self {
        let space = value.space().clone();
        value
            .into_pieces()
            .fold(empty_multi(space.clone()), |pw, (domain, item)| {
                pw.add_piece(domain, MultiAff::new_in_space(space.clone(), vec![item]))
            })
    }

    /// Convert separate coordinate partitions into one common partition.
    ///
    /// # Panics
    ///
    /// Panics if the conversion is interrupted.
    #[must_use]
    pub fn from_multi_pw_aff(value: MultiPwAff) -> Self {
        Self::try_from_multi_pw_aff(value).expect("piecewise partition conversion failed")
    }

    /// Convert separate coordinate partitions into one common partition.
    ///
    /// # Errors
    ///
    /// Returns an error if the conversion is interrupted.
    pub fn try_from_multi_pw_aff(value: MultiPwAff) -> IslResult<Self> {
        let (space, elements, domain) = value.core.into_parts();
        space.ctx().check_tick()?;
        let domain = domain.unwrap_or_else(|| set_universe_for_expression_domain(&space));
        let mut pieces = vec![(domain, Vec::new())];
        for item in elements {
            let mut next = Vec::new();
            for (domain, tuple) in pieces {
                for (other, component) in item.pieces() {
                    space.ctx().check_tick()?;
                    let common = domain.clone().try_intersect(other)?;
                    if !common.try_is_empty()? {
                        let mut tuple = tuple.clone();
                        tuple.push(component);
                        next.push((common, tuple));
                    }
                }
            }
            pieces = next;
        }
        Ok(pieces
            .into_iter()
            .fold(empty_multi(space.clone()), |pw, (domain, tuple)| {
                pw.add_piece(domain, MultiAff::new_in_space(space.clone(), tuple))
            }))
    }

    /// Extract one scalar coordinate.
    ///
    /// # Panics
    ///
    /// Panics if the coordinate is out of bounds or the context interrupts the operation.
    #[must_use]
    pub fn pw_aff_at(&self, position: usize) -> PwAff {
        self.try_pw_aff_at(position)
            .expect("piecewise coordinate out of bounds")
    }

    /// Extract one scalar coordinate.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid coordinate or interruption.
    pub fn try_pw_aff_at(&self, position: usize) -> IslResult<PwAff> {
        self.ctx().check_tick()?;
        let n = self
            .space()
            .tuple_dim(multi_result_tuple(self.space()))
            .unwrap_or(0);
        if position >= n {
            return Err(invalid("piecewise coordinate out of bounds"));
        }
        for _ in self.pieces() {
            self.ctx().check_tick()?;
        }
        Ok(PwAff::scalar_component(self.clone(), position, false))
    }

    binary!(union_lexmin, try_union_lexmin, Self, Self, |left, right| {
        left.lex_union(right, MultiAff::try_lex_le_set)
    });
    binary!(union_lexmax, try_union_lexmax, Self, Self, |left, right| {
        left.lex_union(right, MultiAff::try_lex_ge_set)
    });

    fn lex_union(
        self,
        other: Self,
        compare: fn(MultiAff, MultiAff) -> IslResult<Set>,
    ) -> IslResult<Self> {
        let (left, right) = Self::align_pieces(self, other)?;
        if left.is_empty() {
            return Ok(right);
        }
        if right.is_empty() {
            return Ok(left);
        }
        let space = left.space().clone();
        let left = sort_unique(
            left.into_pieces(),
            compare_multi_affines,
            MultiAff::plain_is_equal,
        )?;
        let right = sort_unique(
            right.into_pieces(),
            compare_multi_affines,
            MultiAff::plain_is_equal,
        )?;
        let mut left_cells: Vec<_> = left.iter().map(|(domain, _)| domain.clone()).collect();
        let mut right_cells: Vec<_> = right.iter().map(|(domain, _)| domain.clone()).collect();
        for (left_cell, (left_domain, left_value)) in left_cells.iter_mut().zip(&left) {
            for (right_cell, (right_domain, right_value)) in right_cells.iter_mut().zip(&right) {
                space.ctx().check_tick()?;
                if left_domain.try_is_disjoint_from(right_domain)? {
                    continue;
                }
                // Prefer a tie assignment that preserves an entire input piece.
                if right_domain.try_is_subset(left_domain)? {
                    let better = compare(left_value.clone(), right_value.clone())?;
                    if better.try_is_empty()? || left_domain.try_is_subset(&better)? {
                        update_lex_cells(right_cell, right_domain, left_cell, left_domain, better)?;
                        continue;
                    }
                }
                let better = compare(right_value.clone(), left_value.clone())?;
                update_lex_cells(left_cell, left_domain, right_cell, right_domain, better)?;
            }
        }
        let mut left = left
            .into_iter()
            .map(|(_, value)| value)
            .zip(left_cells)
            .peekable();
        let mut right = right
            .into_iter()
            .map(|(_, value)| value)
            .zip(right_cells)
            .peekable();
        let mut result = Self::empty_in_space(space, None);
        while let (Some((a, _)), Some((b, _))) = (left.peek(), right.peek()) {
            result.ctx().check_tick()?;
            let (value, domain) = match compare_multi_affines(a, b) {
                std::cmp::Ordering::Less => left.next().expect("left piece"),
                std::cmp::Ordering::Greater => right.next().expect("right piece"),
                std::cmp::Ordering::Equal => {
                    let (value, domain) = left.next().expect("left piece");
                    let (_, other_domain) = right.next().expect("right piece");
                    (value, domain.try_union(other_domain)?)
                }
            };
            result = result.add_piece(domain, value);
        }
        for (value, domain) in left.chain(right) {
            result = result.add_piece(domain, value);
        }
        Ok(result)
    }

    fn product(self, other: Self, flat: bool) -> IslResult<Self> {
        check_named_alignment(self.space(), other.space())?;
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        if left.domain_space() != right.domain_space() {
            return Err(invalid("range product domains differ"));
        }
        let space = if left.space().is_map() && right.space().is_map() {
            let left_space = MapSpace::try_from_space(left.space().clone()).expect("map space");
            let right_space = MapSpace::try_from_space(right.space().clone()).expect("map space");
            let product = left_space.range_product(right_space);
            if flat {
                product.flatten_range().into_space()
            } else {
                product.into_space()
            }
        } else {
            let product = set_space(left.space()).product(set_space(right.space()));
            if flat {
                product.flatten().into_space()
            } else {
                product.into_space()
            }
        };
        let mut result = empty_multi(space.clone());
        for (domain, value) in left.pieces() {
            for (other_domain, other_value) in right.pieces() {
                result.ctx().check_tick()?;
                let common = domain.clone().try_intersect(other_domain)?;
                if !common.try_is_empty()? {
                    let tuple = value.iter().chain(other_value.iter()).cloned().collect();
                    result = result.add_piece(common, MultiAff::new_in_space(space.clone(), tuple));
                }
            }
        }
        Ok(result)
    }

    binary!(
        range_product,
        try_range_product,
        Self,
        Self,
        |value, other| { value.product(other, false) }
    );
    binary!(
        flat_range_product,
        try_flat_range_product,
        Self,
        Self,
        |value, other| { value.product(other, true) }
    );

    fn factor(self, range: bool) -> IslResult<Self> {
        let full = self.space().clone();
        let result = if let Ok(map) = MapSpace::try_from_space(full.clone()) {
            if !map.range_is_wrapping() {
                return Err(invalid("expected a wrapped range tuple"));
            }
            if range {
                map.range_factor_range().into_space()
            } else {
                map.range_factor_domain().into_space()
            }
        } else {
            let set = set_space(&full);
            if !set.is_wrapping() {
                return Err(invalid("expected a wrapped range tuple"));
            }
            let map = set.unwrap();
            if range {
                map.range().into_space()
            } else {
                map.domain().into_space()
            }
        };
        let n = result
            .tuple_dim(multi_result_tuple(&result))
            .expect("result dimension");
        let count = full
            .tuple_dim(multi_result_tuple(&full))
            .expect("result dimension");
        let skip = if range { count - n } else { 0 };
        let mut output = empty_multi(result.clone());
        for (domain, value) in self.into_pieces() {
            output.ctx().check_tick()?;
            let elements = value.iter().skip(skip).take(n).cloned().collect();
            output = output.add_piece(domain, MultiAff::new_in_space(result.clone(), elements));
        }
        Ok(output)
    }

    unary!(
        range_factor_domain,
        try_range_factor_domain,
        Self,
        |value| { value.factor(false) }
    );
    unary!(range_factor_range, try_range_factor_range, Self, |value| {
        value.factor(true)
    });

    binary!(
        pullback_pw_multi_aff,
        try_pullback_pw_multi_aff,
        Self,
        Self,
        |outer, inner| {
            check_named_alignment(outer.space(), inner.space())?;
            let outer = outer.align_params(inner.space());
            let inner = inner.align_params(outer.space());
            if !outer.domain_space().tuple_is_equal(
                SpaceTuple::Set,
                inner.space(),
                multi_result_tuple(inner.space()),
            ) {
                return Err(invalid("pullback tuples differ"));
            }
            let space = if inner.space().is_map() {
                inner.space().clone().join_raw(outer.space().clone())
            } else {
                outer.space().clone().range_raw()
            };
            let mut result = empty_multi(space);
            for (domain, affine) in inner.into_pieces() {
                let pulled = outer
                    .clone()
                    .try_pullback_multi_aff(affine)?
                    .try_intersect_domain(domain)?;
                for (domain, value) in pulled.into_pieces() {
                    result.ctx().check_tick()?;
                    result = result.add_piece(domain, value);
                }
            }
            Ok(result)
        }
    );

    binary!(
        pullback_multi_pw_aff,
        try_pullback_multi_pw_aff,
        MultiPwAff,
        Self,
        |outer, inner| { outer.try_pullback_pw_multi_aff(Self::try_from_multi_pw_aff(inner)?) }
    );
}

impl MultiPwAff {
    unary!(coalesce, try_coalesce, Self, |value| {
        value.transform(PwAff::try_coalesce)
    });

    /// Construct the zero mapping.
    ///
    /// # Panics
    ///
    /// Panics if the space has no result tuple.
    #[must_use]
    pub fn zero(space: Space) -> Self {
        Self::from_multi_aff(MultiAff::zero(space))
    }

    /// Construct an identity mapping.
    ///
    /// # Panics
    ///
    /// Panics if the domain and range tuples differ.
    #[must_use]
    pub fn identity(space: MapSpace) -> Self {
        Self::from_multi_aff(MultiAff::identity(space))
    }

    /// Construct the identity mapping on a set.
    ///
    /// # Panics
    ///
    /// Panics if the space has no set tuple.
    #[must_use]
    pub fn identity_on_domain(space: SetSpace) -> Self {
        Self::from_multi_aff(MultiAff::identity_on_domain(space))
    }

    /// Wrap a scalar affine expression as a single coordinate.
    #[must_use]
    pub fn from_aff(value: Aff) -> Self {
        Self::from_pw_aff(PwAff::from_aff(value))
    }

    /// Wrap a scalar piecewise affine expression as a single coordinate.
    #[must_use]
    pub fn from_pw_aff(value: PwAff) -> Self {
        Self::new_in_space(value.space().clone(), vec![value], None)
    }

    /// Convert a multi-affine mapping into separate coordinate expressions.
    #[must_use]
    pub fn from_multi_aff(value: MultiAff) -> Self {
        let (space, elements) = value.into_elements();
        let domain = elements
            .is_empty()
            .then(|| set_universe_for_expression_domain(&space));
        Self::new_in_space(
            space,
            elements.into_iter().map(PwAff::from_aff).collect(),
            domain,
        )
    }

    /// Split a common partition into separate coordinate partitions.
    ///
    /// # Panics
    ///
    /// Panics if this operation is interrupted.
    #[must_use]
    pub fn from_pw_multi_aff(value: PwMultiAff) -> Self {
        Self::try_from_pw_multi_aff(value).expect("piecewise partition conversion failed")
    }

    /// Split a common partition into separate coordinate partitions.
    ///
    /// # Errors
    ///
    /// Returns an error if this operation is interrupted.
    pub fn try_from_pw_multi_aff(value: PwMultiAff) -> IslResult<Self> {
        let space = value.space().clone();
        space.ctx().check_tick()?;
        let n = space
            .tuple_dim(multi_result_tuple(&space))
            .ok_or_else(|| invalid("expression requires a result tuple"))?;
        let domain = value.explicit_domain();
        let scalar = scalar_expression_space(value.domain_space());
        let mut elements = vec![PwAff::empty_in_space(scalar); n];
        for (domain, affine) in value.into_pieces() {
            for (coordinate, value) in elements.iter_mut().zip(affine.iter()) {
                space.ctx().check_tick()?;
                *coordinate = coordinate.clone().add_piece(domain.clone(), value.clone());
            }
        }
        Ok(Self::new_in_space(space, elements, domain))
    }

    /// Return the shared domain of every coordinate.
    ///
    /// # Panics
    ///
    /// Panics if the operation fails or is interrupted.
    #[must_use]
    pub fn domain(&self) -> Set {
        self.try_domain()
            .expect("cannot compute multi-piecewise affine domain")
    }

    /// Return the shared domain of every coordinate.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_domain(&self) -> IslResult<Set> {
        self.ctx().check_tick()?;
        if let Some(domain) = self.explicit_domain() {
            return Ok(domain.clone());
        }
        self.iter().try_fold(
            set_universe_for_expression_domain(self.space()),
            |domain, item| domain.try_intersect(item.domain()),
        )
    }

    unary!(params, try_params, Set, |value| {
        value.try_domain()?.try_params()
    });

    fn transform(self, mut f: impl FnMut(PwAff) -> IslResult<PwAff>) -> IslResult<Self> {
        let (space, elements, domain) = self.core.into_parts();
        let elements = elements
            .into_iter()
            .map(|item| {
                space.ctx().check_tick()?;
                f(item)
            })
            .collect::<IslResult<_>>()?;
        Ok(Self::new_in_space(space, elements, domain))
    }

    fn transform_context(self, context: Set, params: bool, gist: bool) -> IslResult<Self> {
        check_named_alignment(self.space(), context.space())?;
        let value = self.align_params(context.space());
        let context = context.align_params_to(value.space());
        let (space, items, domain) = value.core.into_parts();
        let domain = domain
            .map(|domain| match (gist, params) {
                (true, true) => domain.try_gist_params(context.clone()),
                (true, false) => domain.try_gist(context.clone()),
                (false, _) => restrict(domain, context.clone(), params),
            })
            .transpose()?;
        let elements = items
            .into_iter()
            .map(|item| match (gist, params) {
                (true, true) => item.try_gist_params(context.clone()),
                (true, false) => item.try_gist(context.clone()),
                (false, true) => item.try_intersect_params(context.clone()),
                (false, false) => item.try_intersect_domain(context.clone()),
            })
            .collect::<IslResult<_>>()?;
        Ok(Self::new_in_space(space, elements, domain))
    }

    binary!(
        intersect_domain,
        try_intersect_domain,
        Set,
        Self,
        |value, domain| {
            let params = domain.space().is_params();
            value.transform_context(domain, params, false)
        }
    );

    binary!(
        intersect_params,
        try_intersect_params,
        Set,
        Self,
        |value, domain| { value.transform_context(domain, true, false) }
    );

    binary!(gist, try_gist, Set, Self, |value, domain| {
        value.transform_context(domain, false, true)
    });

    binary!(gist_params, try_gist_params, Set, Self, |value, domain| {
        value.transform_context(domain, true, true)
    });

    /// Negate every component.
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn neg(self) -> Self {
        let (space, elements, domain) = self.core.into_parts();
        Self::new_in_space(
            space,
            elements.into_iter().map(PwAff::neg).collect(),
            domain,
        )
    }

    fn combine(
        self,
        other: Self,
        combine: impl Fn(PwAff, PwAff) -> IslResult<PwAff>,
    ) -> IslResult<Self> {
        check_named_alignment(self.space(), other.space())?;
        let left = self.align_params(other.space());
        let right = other.align_params(left.space());
        if left.space() != right.space() {
            return Err(invalid("multi-piecewise affine spaces differ"));
        }
        let (space, elements, domain) = left.core.into_parts();
        let (_, other, other_domain) = right.core.into_parts();
        let domain = domain
            .zip(other_domain)
            .map(|(a, b)| a.try_intersect(b))
            .transpose()?;
        let elements = elements
            .into_iter()
            .zip(other)
            .map(|(a, b)| combine(a, b))
            .collect::<IslResult<_>>()?;
        Ok(Self::new_in_space(space, elements, domain))
    }

    binary!(add, try_add, Self, Self, |left, right| {
        left.combine(right, PwAff::try_add)
    });
    binary!(sub, try_sub, Self, Self, |left, right| {
        left.combine(right, PwAff::try_sub)
    });

    scalar_operation!(scale_val, try_scale_val, |pw, value| {
        if !value.is_finite() {
            return Err(invalid("scale factor must be rational"));
        }
        pw.transform(|item| item.try_scale_val(&value))
    });

    scalar_operation!(scale_down_val, try_scale_down_val, |pw, value| {
        if !value.is_finite() || !value.is_positive() {
            return Err(invalid("scale divisor must be positive and rational"));
        }
        pw.transform(|item| item.try_scale_down_val(&value))
    });

    binary!(
        pullback_multi_aff,
        try_pullback_multi_aff,
        MultiAff,
        Self,
        |outer, inner| {
            check_named_alignment(outer.space(), inner.space())?;
            let outer = outer.align_params(inner.space());
            let inner = inner.align_params(outer.space());
            let space = composition_space(outer.space(), inner.space())?;
            let (old_space, elements, domain) = outer.core.into_parts();
            let elements = elements
                .into_iter()
                .map(|item| item.try_pullback_multi_aff(inner.clone()))
                .collect::<IslResult<_>>()?;
            let domain = domain
                .map(|dom| dom.try_preimage_multi_aff(inner))
                .transpose()?;
            debug_assert!(old_space.has_equal_params(&space));
            Ok(Self::new_in_space(space, elements, domain))
        }
    );

    binary!(
        pullback_pw_multi_aff,
        try_pullback_pw_multi_aff,
        PwMultiAff,
        Self,
        |outer, inner| {
            check_named_alignment(outer.space(), inner.space())?;
            let outer = outer.align_params(inner.space());
            let inner = inner.align_params(outer.space());
            let space = composition_space(outer.space(), inner.space())?;
            let (_, elements, domain) = outer.core.into_parts();
            let elements = elements
                .into_iter()
                .map(|item| item.try_pullback_pw_multi_aff(inner.clone()))
                .collect::<IslResult<_>>()?;
            let domain = domain
                .map(|dom| dom.try_preimage_pw_multi_aff(inner))
                .transpose()?;
            Ok(Self::new_in_space(space, elements, domain))
        }
    );

    binary!(
        pullback_multi_pw_aff,
        try_pullback_multi_pw_aff,
        Self,
        Self,
        |outer, inner| {
            outer.try_pullback_pw_multi_aff(PwMultiAff::try_from_multi_pw_aff(inner)?)
        }
    );

    fn into_range_mapping(self) -> IslResult<Self> {
        if self.space().is_map() {
            return Err(invalid("set bounds must be defined on parameters"));
        }
        let (space, elements, domain) = self.core.into_parts();
        let space = MapSpace::from_range(set_space(&space));
        let domain_space = space.clone().domain().into_space();
        let morph = |mut set: Set| {
            set.reset_equal_dim_space(domain_space.clone());
            set
        };
        let elements = elements
            .into_iter()
            .map(|item| {
                let mut result = PwAff::empty(set_space(&domain_space));
                for (domain, mut affine) in item.into_pieces() {
                    result.ctx().check_tick()?;
                    affine.reset_domain_space(&domain_space);
                    result = result.add_piece(morph(domain), affine);
                }
                Ok(result)
            })
            .collect::<IslResult<_>>()?;
        Ok(Self::new(space, elements, domain.map(morph)))
    }
}

fn composition_space(outer: &Space, inner: &Space) -> IslResult<Space> {
    if !expression_domain_space(outer).tuple_is_equal(
        SpaceTuple::Set,
        inner,
        multi_result_tuple(inner),
    ) {
        return Err(invalid("pullback tuples differ"));
    }
    Ok(if inner.is_map() {
        inner.clone().join_raw(outer.clone())
    } else {
        outer.clone().range_raw()
    })
}

macro_rules! graph_conversion {
    ($ty:ty) => {
        impl $ty {
            /// Construct the graph of a piecewise tuple.
            ///
            /// # Panics
            ///
            /// Panics if graph construction fails or is interrupted.
            #[must_use]
            pub fn from_multi_pw_aff(value: MultiPwAff) -> Self {
                Self::try_from_multi_pw_aff(value).expect("cannot construct piecewise graph")
            }

            /// Construct the graph of a piecewise tuple.
            ///
            /// # Errors
            ///
            /// Returns an error if the conversion fails or is interrupted.
            pub fn try_from_multi_pw_aff(value: MultiPwAff) -> IslResult<Self> {
                Self::try_from_pw_multi_aff(PwMultiAff::try_from_multi_pw_aff(value)?)
            }
        }
    };
}
graph_conversion!(Set);
graph_conversion!(Map);

impl Map {
    fn bound_multi_pw_aff(self, bound: MultiPwAff, upper: bool) -> IslResult<Self> {
        check_named_alignment(self.space(), bound.space())?;
        let map = self.align_params_to(bound.space());
        let bound = bound.align_params(map.space());
        let space = MapSpace::try_from_space(map.space().clone())
            .map_err(|_| invalid("bounds require a map space"))?;
        if map.space() != bound.space() {
            return Err(invalid("bound mapping space differs from map space"));
        }
        if let Some(domain) = bound.explicit_domain() {
            return map.try_intersect_domain(domain.clone());
        }
        let domain = space.clone().domain();
        let wrapped = space.wrap();
        let project = projection(wrapped.clone(), domain.clone(), 0)?;
        let mut constraints = Set::universe(wrapped.clone());
        let local = LocalSpace::from(wrapped.into_space());
        let offset = domain.as_space().dim(SpaceDim::Set).unwrap_or(0);
        for (i, piece) in bound.iter().enumerate() {
            constraints.ctx().check_tick()?;
            let bound = piece.try_pullback_multi_aff(project.clone())?;
            let coordinate = PwAff::from_aff(Aff::try_var_on_domain(
                local.clone(),
                SetDim::Set,
                offset + i,
            )?);
            let allowed = if upper {
                coordinate.try_le_set(bound)?
            } else {
                coordinate.try_ge_set(bound)?
            };
            constraints = constraints.try_intersect(allowed)?;
        }
        map.try_intersect(constraints.try_unwrap()?)
    }

    binary!(
        lower_bound_multi_pw_aff,
        try_lower_bound_multi_pw_aff,
        MultiPwAff,
        Self,
        |map, bound| { map.bound_multi_pw_aff(bound, false) }
    );

    binary!(
        upper_bound_multi_pw_aff,
        try_upper_bound_multi_pw_aff,
        MultiPwAff,
        Self,
        |map, bound| { map.bound_multi_pw_aff(bound, true) }
    );
}

impl Set {
    binary!(
        lower_bound_multi_pw_aff,
        try_lower_bound_multi_pw_aff,
        MultiPwAff,
        Self,
        |set, bound| {
            Map::from_range(set)
                .try_lower_bound_multi_pw_aff(bound.into_range_mapping()?)?
                .try_range()
        }
    );

    binary!(
        upper_bound_multi_pw_aff,
        try_upper_bound_multi_pw_aff,
        MultiPwAff,
        Self,
        |set, bound| {
            Map::from_range(set)
                .try_upper_bound_multi_pw_aff(bound.into_range_mapping()?)?
                .try_range()
        }
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BasicSet, Constraint, Context};

    #[test]
    fn union_piecewise_multi_affine_accepts_semantically_disjoint_domains() {
        let ctx = Context::new();
        let local = LocalSpace::from(ctx.set_space(0, 1)).add_division(2, ctx.int_vec([0, 1]));
        let parity = |c| {
            Set::from_basic_set(BasicSet::from_constraints(
                local.clone(),
                vec![Constraint::equality(local.clone(), ctx.int_vec([c, 1, -2]))],
            ))
        };
        let first =
            PwMultiAff::identity(MapSpace::anonymous(&ctx, 0, 1, 1)).intersect_domain(parity(0));
        let second =
            PwMultiAff::identity(MapSpace::anonymous(&ctx, 0, 1, 1)).intersect_domain(parity(-1));
        let multi = crate::UnionPwMultiAff::from_pw_multi_aff(first.clone());
        let merged = multi.clone().try_add_pw_multi_aff(second).unwrap();
        assert_eq!(merged.len(), 1);
        assert!(merged.entries().next().unwrap().try_is_disjoint().unwrap());
        assert!(matches!(
            multi.try_add_pw_multi_aff(first),
            Err(IslError::Invalid(_))
        ));

        let local = LocalSpace::from(ctx.set_space(0, 2));
        let half = |row| {
            Set::from_basic_set(BasicSet::from_constraints(
                local.clone(),
                vec![Constraint::inequality(local.clone(), ctx.int_vec(row))],
            ))
        };
        let positive = half([0, 1, 1]);
        let negative = half([-1, -1, -1]);
        let left = PwMultiAff::zero(ctx.map_space(0, 2, 1)).intersect_domain(positive);
        let right = PwMultiAff::zero(ctx.map_space(0, 2, 1).set_tuple_name(SpaceTuple::Out, "R"))
            .intersect_domain(negative);
        assert_eq!(
            crate::UnionPwMultiAff::from_pw_multi_aff(left)
                .try_add_pw_multi_aff(right)
                .unwrap()
                .len(),
            2
        );
    }

    #[test]
    fn fractional_pos_set_ceil_and_empty_gist_validation_match_c() {
        let ctx = Context::new();
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let x = Aff::var_on_domain(local.clone(), SetDim::Set, 0);
        let half_shifted = x.clone().add_constant_val(1).scale_down_val(2);
        let pos = PwAff::from_aff(half_shifted).pos_set();
        let origin = Point::new(SetSpace::anonymous(&ctx, 0, 1), 1, ctx.int_vec([0]));
        let minus_one = Point::new(SetSpace::anonymous(&ctx, 0, 1), 1, ctx.int_vec([-1]));
        assert!(pos.contains_point(&origin));
        assert!(!pos.contains_point(&minus_one));

        let ceil_half = x.clone().scale_down_val(2).ceil();
        let expected_ceil = x.add_constant_val(1).scale_down_val(2).floor();
        assert!(ceil_half.plain_is_equal(&expected_ceil));

        let empty_pw = PwAff::empty(SetSpace::anonymous(&ctx, 0, 1));
        let wrong_context = Set::universe(SetSpace::anonymous(&ctx, 0, 2));
        assert!(matches!(
            empty_pw.try_gist(wrong_context),
            Err(IslError::Invalid(_))
        ));
    }
}
