use super::{AstLoopType, Schedule, ScheduleNode, parameters_match, transforms::invalid};
use crate::{Id, IslResult, MultiUnionPwAff, Set, UnionMap, UnionPwMultiAff, UnionSet};
use std::borrow::Borrow;

/// Band attributes. Empty vectors retain the defaults. Otherwise provide one
/// value per member. Explicit loop types override those in AST build options.
#[derive(Clone, Default)]
pub struct BandSpec {
    pub permutable: bool,
    pub coincident: Vec<bool>,
    pub ast_loop_types: Vec<AstLoopType>,
    pub isolate_ast_loop_types: Vec<AstLoopType>,
    pub ast_build_options: Option<UnionSet>,
}

impl BandSpec {
    fn apply(self, mut node: ScheduleNode) -> IslResult<ScheduleNode> {
        let n = node.band_n_member();
        for count in [
            self.coincident.len(),
            self.ast_loop_types.len(),
            self.isolate_ast_loop_types.len(),
        ] {
            if count != 0 && count != n {
                return Err(invalid("band attribute count does not match band width"));
            }
        }
        if let Some(options) = self.ast_build_options {
            node.ctx().assert_same(options.ctx());
            if !parameters_match(
                node.band_partial_schedule().space(),
                options.parameter_space(),
            ) {
                return Err(invalid(
                    "AST build options have a different parameter space",
                ));
            }
            node = node.band_set_ast_build_options(options);
        }
        node = node.band_set_permutable(self.permutable);
        for (i, v) in self.coincident.into_iter().enumerate() {
            node = node.band_member_set_coincident(i, v);
        }
        for (i, v) in self.ast_loop_types.into_iter().enumerate() {
            node = node.band_member_set_ast_loop_type(i, v);
        }
        for (i, v) in self.isolate_ast_loop_types.into_iter().enumerate() {
            node = node.band_member_set_isolate_ast_loop_type(i, v);
        }
        Ok(node)
    }
}

/// A schedule subtree. Sequence and set branches always carry a filter.
#[derive(Clone)]
#[must_use]
pub struct ScheduleSpec(Kind);
#[derive(Clone)]
enum Kind {
    Leaf,
    Band(MultiUnionPwAff, Box<BandSpec>, Box<ScheduleSpec>),
    Context(Set, Box<ScheduleSpec>),
    Guard(Set, Box<ScheduleSpec>),
    Mark(Id, Box<ScheduleSpec>),
    Filter(UnionSet, Box<ScheduleSpec>),
    Expansion(UnionPwMultiAff, UnionMap, Box<ScheduleSpec>),
    Extension(UnionMap, Box<ScheduleSpec>),
    Branches {
        sequence: bool,
        branches: Vec<(UnionSet, ScheduleSpec)>,
    },
}

impl ScheduleSpec {
    pub fn leaf() -> Self {
        Self(Kind::Leaf)
    }
    pub fn band(partial: impl Borrow<MultiUnionPwAff>, child: Self) -> Self {
        Self::band_with_options(partial, BandSpec::default(), child)
    }
    pub fn band_with_options(
        partial: impl Borrow<MultiUnionPwAff>,
        options: BandSpec,
        child: Self,
    ) -> Self {
        Self(Kind::Band(
            partial.borrow().clone(),
            Box::new(options),
            Box::new(child),
        ))
    }
    pub fn context(context: impl Borrow<Set>, child: Self) -> Self {
        Self(Kind::Context(context.borrow().clone(), Box::new(child)))
    }
    pub fn guard(guard: impl Borrow<Set>, child: Self) -> Self {
        Self(Kind::Guard(guard.borrow().clone(), Box::new(child)))
    }
    pub fn filter(filter: impl Borrow<UnionSet>, child: Self) -> Self {
        Self(Kind::Filter(filter.borrow().clone(), Box::new(child)))
    }
    pub fn mark(id: impl Borrow<Id>, child: Self) -> Self {
        Self(Kind::Mark(id.borrow().clone(), Box::new(child)))
    }
    pub fn expansion(
        contraction: impl Borrow<UnionPwMultiAff>,
        expansion: impl Borrow<UnionMap>,
        child: Self,
    ) -> Self {
        Self(Kind::Expansion(
            contraction.borrow().clone(),
            expansion.borrow().clone(),
            Box::new(child),
        ))
    }
    pub fn extension(extension: impl Borrow<UnionMap>, child: Self) -> Self {
        Self(Kind::Extension(extension.borrow().clone(), Box::new(child)))
    }
    pub fn sequence(branches: impl IntoIterator<Item = (UnionSet, Self)>) -> Self {
        Self(Kind::Branches {
            sequence: true,
            branches: branches.into_iter().collect(),
        })
    }
    pub fn set(branches: impl IntoIterator<Item = (UnionSet, Self)>) -> Self {
        Self(Kind::Branches {
            sequence: false,
            branches: branches.into_iter().collect(),
        })
    }

    // Return the updated cursor at the same depth so siblings see prior edits.
    fn lower(self, node: ScheduleNode) -> IslResult<ScheduleNode> {
        node.ctx().check_tick()?;
        let (parent, child) = match self.0 {
            Kind::Leaf => return Ok(node),
            Kind::Band(partial, opts, c) => {
                (opts.apply(node.try_insert_partial_schedule(partial)?)?, c)
            }
            Kind::Context(v, c) => (node.try_insert_context(v)?, c),
            Kind::Guard(v, c) => (node.try_insert_guard(v)?, c),
            Kind::Filter(v, c) => (node.try_insert_filter(v)?, c),
            Kind::Mark(v, c) => (node.insert_mark(v), c),
            Kind::Expansion(contraction, expansion, c) => {
                node.ctx().assert_same(contraction.ctx());
                node.ctx().assert_same(expansion.ctx());
                crate::relation::check_named_alignment(
                    node.schedule().parameter_space(),
                    contraction.parameter_space(),
                )?;
                crate::relation::check_named_alignment(
                    node.schedule().parameter_space(),
                    expansion.parameter_space(),
                )?;
                (node.insert_expansion(contraction, expansion), c)
            }
            Kind::Extension(v, c) => {
                node.ctx().assert_same(v.ctx());
                crate::relation::check_named_alignment(
                    node.schedule().parameter_space(),
                    v.parameter_space(),
                )?;
                (node.insert_extension(v), c)
            }
            Kind::Branches { sequence, branches } => {
                let (filters, subtrees): (Vec<_>, Vec<_>) = branches.into_iter().unzip();
                let mut current = if sequence {
                    node.try_insert_sequence(filters)?
                } else {
                    node.try_insert_set(filters)?
                };
                for (i, subtree) in subtrees.into_iter().enumerate() {
                    current = subtree.lower(current.child(i).first_child())?.ancestor(2);
                }
                return Ok(current);
            }
        };
        Ok(child.lower(parent.first_child())?.parent())
    }
}
impl Schedule {
    /// # Errors
    /// Returns an error for invalid attributes, incompatible spaces or interruption.
    /// # Panics
    /// Panics if handles belong to different contexts.
    pub fn try_from_spec(domain: impl Borrow<UnionSet>, spec: ScheduleSpec) -> IslResult<Self> {
        let node = spec.lower(Self::from_domain(domain).root().first_child())?;
        Ok(node.schedule().clone())
    }
    /// # Panics
    /// Panics if the specification is invalid or construction is interrupted.
    #[must_use]
    #[track_caller]
    pub fn from_spec(domain: impl Borrow<UnionSet>, spec: ScheduleSpec) -> Self {
        Self::try_from_spec(domain, spec).expect("invalid schedule tree")
    }
    /// Descend from the root.
    /// # Panics
    /// Panics for an invalid child index.
    #[track_caller]
    pub fn at(&self, path: impl IntoIterator<Item = usize>) -> ScheduleNode {
        self.root().at(path)
    }
}
impl ScheduleNode {
    /// Descend relative to this cursor.
    /// # Panics
    /// Panics for an invalid child index.
    #[track_caller]
    pub fn at(mut self, path: impl IntoIterator<Item = usize>) -> Self {
        for index in path {
            self = self.child(index);
        }
        self
    }
}
