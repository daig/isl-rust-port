// Stride detection based on MIT-licensed isl_stride.c.

use crate::int::Int;
use crate::{
    Aff, IntVec, LimitResult, LocalSpace, Map, MapDim, Set, SetDim, SpaceDim, StrideInfo, Val,
};

impl Set {
    /// Return the stride and affine residue of a set coordinate.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn stride_info(&self, pos: usize) -> LimitResult<StrideInfo> {
        let (stride, offset) = self.detect_stride(pos, true)?;
        let offset =
            offset.unwrap_or_else(|| Aff::zero_on_domain(LocalSpace::from(self.space().clone())));
        Ok(StrideInfo::new(stride, offset))
    }

    /// Return the stride of a set coordinate.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn stride(&self, pos: usize) -> LimitResult<Val> {
        self.detect_stride(pos, false).map(|(stride, _)| stride)
    }

    fn detect_stride(&self, pos: usize, want_offset: bool) -> LimitResult<(Val, Option<Aff>)> {
        assert!(
            self.space().is_proper_set() && pos < self.space().dim(SpaceDim::Set).unwrap_or(0),
            "stride requires a set coordinate"
        );
        let ctx = self.ctx();
        ctx.check_tick()?;
        let hull = self.clone().affine_hull()?;
        let data = hull.core.data();
        let first_div = 1 + self.space().total_dim();
        let col = 1 + self.space().n_param() + pos;
        let mut stride = Int::one();
        let mut offset: Option<Aff> = None;
        let local = want_offset.then(|| LocalSpace::from(self.space().clone()));

        for i in 0..data.eq.rows() {
            ctx.check_tick()?;
            let row = data.eq.row(i);
            let coefficient = &row[col];
            if coefficient.is_zero() {
                continue;
            }
            let mut div_gcd = Int::zero();
            for value in &row[first_div..] {
                ctx.check_tick()?;
                div_gcd = div_gcd.gcd(value);
            }
            let common = div_gcd.gcd(coefficient);
            let step = div_gcd.div_exact(&common);
            if step <= 1 {
                continue;
            }
            if let Some(local) = &local {
                let (_, inverse, _) = coefficient.div_exact(&common).gcdext(&step);
                let scale = -inverse;
                let mut residue: Vec<_> = row[..first_div].iter().map(|c| c * &scale).collect();
                residue[col] = Int::zero();
                let aff = Aff::from_coefficients(
                    local.clone(),
                    Val::from_integer(ctx, common),
                    IntVec::from_ints(ctx, residue),
                );
                offset = Some(if let Some(previous) = offset {
                    let (g, a, b) = step.gcdext(&stride);
                    let t1 = &b * &stride.div_exact(&g);
                    let t2 = (&a * &step).div_exact(&g);
                    aff.scale_val(Val::from_integer(ctx, t1))
                        .add(previous.scale_val(Val::from_integer(ctx, t2)))
                } else {
                    aff
                });
            }
            stride = stride.lcm(&step);
        }
        Ok((Val::from_integer(ctx, stride), offset))
    }
}

impl Map {
    /// Return the stride of a range coordinate and its residue on the domain.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    /// # Panics
    /// Panics if the output position is out of bounds.
    pub fn range_stride_info(&self, pos: usize) -> LimitResult<StrideInfo> {
        assert!(
            pos < self.space().dim(SpaceDim::Out).unwrap_or(0),
            "range stride position out of bounds"
        );
        let n_in = self.space().dim(SpaceDim::In).unwrap_or(0);
        let info = self
            .clone()
            .project_onto(MapDim::Out, pos, 1)?
            .wrap()
            .stride_info(n_in)?;
        let offset = info.offset().clone().domain_factor_domain();
        Ok(StrideInfo::new(info.stride(), offset))
    }
}

impl Aff {
    /// Restrict an expression on a wrapped tuple to its first factor.
    pub(crate) fn domain_factor_domain(mut self) -> Aff {
        let domain = self.local_space().space();
        assert!(domain.is_wrapping(), "affine domain is not a wrapped tuple");
        let map = domain.clone().unwrap();
        let first = map.dim(SpaceDim::In).unwrap_or(0);
        let count = map.dim(SpaceDim::Out).unwrap_or(0);
        assert!(
            !self.involves_dims(SetDim::Set, first, count),
            "affine expression depends on the second factor"
        );
        self.drop_dims_mut(SpaceDim::Set, first, count);
        self.reset_domain_space(&map.domain_raw());
        self
    }
}
