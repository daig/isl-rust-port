use super::{
    AstLoopType, BandState, LOOP_TYPES, Schedule, ScheduleNodeKind, ScheduleTree, ScheduleTreeKind,
    add_loop_types_with, loop_type_space,
};
use crate::stream::{Stream, yaml::append_params};
use crate::{
    Context, IslError, IslResult, MultiUnionPwAff, Set, SetDim, Space, SpaceTuple, UnionMap,
    UnionPwMultiAff, UnionSet,
};
use std::rc::Rc;

impl Stream<'_> {
    pub(crate) fn parse_schedule(&mut self) -> IslResult<Schedule> {
        let tree = self.read_schedule_tree()?;
        if !matches!(
            tree.kind(),
            ScheduleNodeKind::Domain | ScheduleNodeKind::Extension
        ) {
            return Err(self.error("schedule root must be a domain or extension node"));
        }
        let model = collect_params(&tree, self.ctx().params_space(0))?;
        aligned_tree(&tree, &model).map(Schedule::from_root)
    }

    fn read_schedule_tree(&mut self) -> IslResult<Rc<ScheduleTree>> {
        self.nested(Self::schedule_tree)
    }

    fn schedule_tree(&mut self) -> IslResult<Rc<ScheduleTree>> {
        self.yaml_read_start_mapping()?;
        let key = self
            .yaml_key_with_bare_leaf(true)?
            .ok_or_else(|| self.error("expected schedule node key"))?;
        let kind = match key.as_str() {
            "domain" => ScheduleTreeKind::Domain {
                domain: self.in_string(UnionSet::try_read_from_str, Self::try_read_union_set)?,
                child: self.schedule_child()?,
            },
            "extension" => ScheduleTreeKind::Extension {
                extension: self.in_string(UnionMap::try_read_from_str, Self::try_read_union_map)?,
                child: self.schedule_child()?,
            },
            "filter" => ScheduleTreeKind::Filter {
                filter: self.in_string(UnionSet::try_read_from_str, Self::try_read_union_set)?,
                child: self.schedule_child()?,
            },
            "context" => ScheduleTreeKind::Context {
                context: self.in_string(Set::try_read_from_str, Self::try_read_set)?,
                child: self.schedule_child()?,
            },
            "guard" => ScheduleTreeKind::Guard {
                guard: self.in_string(Set::try_read_from_str, Self::try_read_set)?,
                child: self.schedule_child()?,
            },
            "mark" => {
                let mark = self.yaml_id()?;
                let child = self.schedule_child()?;
                if child.is_none() {
                    return Err(self.error("mark requires a child"));
                }
                ScheduleTreeKind::Mark { mark, child }
            }
            "leaf" => ScheduleTreeKind::Leaf,
            "sequence" | "set" => {
                let children = self.yaml_sequence(Self::read_schedule_tree)?;
                if children.is_empty()
                    || children
                        .iter()
                        .any(|child| child.kind() != ScheduleNodeKind::Filter)
                {
                    return Err(self.error("sequence and set nodes require filter children"));
                }
                if key == "sequence" {
                    ScheduleTreeKind::Sequence(children)
                } else {
                    ScheduleTreeKind::Set(children)
                }
            }
            "schedule" | "permutable" | "coincident" | "options" => self.schedule_band(key)?,
            "contraction" | "expansion" => self.schedule_expansion(key)?,
            "child" => return Err(IslError::Unsupported("cannot identify node type".into())),
            _ => return Err(self.error(format!("unknown schedule node key '{key}'"))),
        };
        if self.yaml_next()? {
            return Err(self.error("unexpected schedule node field"));
        }
        self.yaml_read_end_mapping()?;
        Ok(ScheduleTree::new(kind))
    }

    fn schedule_child(&mut self) -> IslResult<Option<Rc<ScheduleTree>>> {
        match self.yaml_key()?.as_deref() {
            Some("child") => self.required_child().map(Some),
            None => Ok(None),
            Some(_) => Err(self.error("expected child")),
        }
    }

    fn required_child(&mut self) -> IslResult<Rc<ScheduleTree>> {
        let child = self.read_schedule_tree()?;
        if child.kind() == ScheduleNodeKind::Domain {
            return Err(self.error("domain nodes must be schedule roots"));
        }
        Ok(child)
    }

    fn schedule_expansion(&mut self, mut key: String) -> IslResult<ScheduleTreeKind> {
        let mut contraction = None;
        let mut expansion = None;
        let mut child = None;
        loop {
            match key.as_str() {
                "contraction" => {
                    contraction = Some(self.in_string(
                        UnionPwMultiAff::try_read_from_str,
                        Self::try_read_union_pw_multi_aff,
                    )?);
                }
                "expansion" => {
                    expansion = Some(
                        self.in_string(UnionMap::try_read_from_str, Self::try_read_union_map)?,
                    );
                }
                "child" => child = Some(self.required_child()?),
                _ => return Err(self.error("unknown expansion field")),
            }
            let Some(next) = self.yaml_key()? else {
                break;
            };
            key = next;
        }
        Ok(ScheduleTreeKind::Expansion {
            contraction: self.require_field(contraction, "contraction")?,
            expansion: self.require_field(expansion, "expansion")?,
            child,
        })
    }

    fn schedule_band(&mut self, mut key: String) -> IslResult<ScheduleTreeKind> {
        let mut partial = None;
        let mut permutable = false;
        let mut coincident = None;
        let mut options = None;
        let mut child = None;
        loop {
            match key.as_str() {
                "schedule" => {
                    partial = Some(self.in_string(
                        MultiUnionPwAff::try_read_from_str,
                        Self::try_read_multi_union_pw_aff,
                    )?);
                }
                "permutable" => permutable = self.yaml_flag()?,
                "coincident" => coincident = Some(self.yaml_sequence(Self::yaml_flag)?),
                "options" => {
                    options = Some(
                        self.in_string(UnionSet::try_read_from_str, Self::try_read_union_set)?,
                    );
                }
                "child" => child = Some(self.required_child()?),
                _ => return Err(self.error("unknown band field")),
            }
            let Some(next) = self.yaml_key()? else {
                break;
            };
            key = next;
        }
        let partial = self.require_field(partial, "schedule")?;
        let n = partial.len();
        let coincident = coincident.unwrap_or_else(|| vec![false; n]);
        if coincident.len() != n {
            return Err(self.error("band coincidence count must equal the schedule arity"));
        }
        let options = options.unwrap_or_else(|| UnionSet::empty(partial.space().clone().params()));
        let controls = read_band_options(&options, n)?;
        let state = BandState::new(
            partial,
            coincident,
            permutable,
            controls.anchored,
            controls.options,
            controls.types,
            controls.isolate_types,
        );
        Ok(ScheduleTreeKind::Band { state, child })
    }
}

struct BandOptions {
    options: UnionSet,
    anchored: bool,
    types: Vec<AstLoopType>,
    isolate_types: Vec<AstLoopType>,
}

fn read_band_options(options: &UnionSet, members: usize) -> IslResult<BandOptions> {
    let params = options.parameter_space();
    let mut result = BandOptions {
        options: UnionSet::empty(params.clone()),
        anchored: false,
        types: vec![AstLoopType::Default; members],
        isolate_types: vec![AstLoopType::Default; members],
    };
    let known = [false, true]
        .into_iter()
        .flat_map(|isolate| {
            LOOP_TYPES
                .into_iter()
                .map(move |(kind, name)| (kind, isolate, loop_type_space(params, name, isolate)))
        })
        .collect::<Vec<_>>();
    for option in options.entries() {
        options.ctx().check_tick()?;
        if let Some((kind, isolate, _)) = known
            .iter()
            .find(|(_, _, space)| option.space() == space.as_space())
        {
            let types = if *isolate {
                &mut result.isolate_types
            } else {
                &mut result.types
            };
            for (i, current) in types.iter_mut().enumerate() {
                if !option
                    .clone()
                    .try_fix_val(SetDim::Set, 0, i)?
                    .try_is_empty()?
                {
                    if *current != AstLoopType::Default {
                        return Err(IslError::Invalid(
                            "conflicting band loop type options".into(),
                        ));
                    }
                    *current = *kind;
                }
            }
        } else {
            result.anchored |= option.space().is_wrapping()
                && option.space().tuple_name(SpaceTuple::Set) == Some("isolate");
            result.options = result.options.add_set(option);
        }
    }
    result.options =
        add_loop_types_with(result.options, &result.types, false, Context::check_tick)?;
    result.options = add_loop_types_with(
        result.options,
        &result.isolate_types,
        true,
        Context::check_tick,
    )?;
    Ok(result)
}

fn collect_params(tree: &ScheduleTree, mut model: Space) -> IslResult<Space> {
    model.ctx().check_tick()?;
    match &tree.kind {
        ScheduleTreeKind::Band { state, .. } => {
            model = append_params(&model, state.partial_schedule.space())?;
            model = append_params(&model, state.ast_build_options.parameter_space())?;
        }
        ScheduleTreeKind::Context { context, .. }
        | ScheduleTreeKind::Guard { guard: context, .. } => {
            model = append_params(&model, context.space())?;
        }
        ScheduleTreeKind::Domain { domain, .. }
        | ScheduleTreeKind::Filter { filter: domain, .. } => {
            model = append_params(&model, domain.parameter_space())?;
        }
        ScheduleTreeKind::Extension { extension, .. } => {
            model = append_params(&model, extension.parameter_space())?;
        }
        ScheduleTreeKind::Expansion {
            contraction,
            expansion,
            ..
        } => {
            model = append_params(&model, contraction.parameter_space())?;
            model = append_params(&model, expansion.parameter_space())?;
        }
        _ => {}
    }
    for child in super::children_of(&tree.kind) {
        model = collect_params(child, model)?;
    }
    Ok(model)
}

fn aligned_tree(tree: &ScheduleTree, model: &Space) -> IslResult<Rc<ScheduleTree>> {
    model.ctx().check_tick()?;
    let align = |child: &Option<Rc<ScheduleTree>>| {
        child
            .as_ref()
            .map(|tree| aligned_tree(tree, model))
            .transpose()
    };
    let kind = match &tree.kind {
        ScheduleTreeKind::Band { state, child } => {
            let mut state = state.clone();
            state.partial_schedule = state.partial_schedule.align_params(model);
            state.ast_build_options = state.ast_build_options.align_params(model);
            ScheduleTreeKind::Band {
                state,
                child: align(child)?,
            }
        }
        ScheduleTreeKind::Context { context, child } => ScheduleTreeKind::Context {
            context: context.clone().align_params_to(model),
            child: align(child)?,
        },
        ScheduleTreeKind::Domain { domain, child } => ScheduleTreeKind::Domain {
            domain: domain.clone().align_params(model),
            child: align(child)?,
        },
        ScheduleTreeKind::Expansion {
            contraction,
            expansion,
            child,
        } => ScheduleTreeKind::Expansion {
            contraction: contraction.clone().align_params(model),
            expansion: expansion.clone().align_params(model),
            child: align(child)?,
        },
        ScheduleTreeKind::Extension { extension, child } => ScheduleTreeKind::Extension {
            extension: extension.clone().align_params(model),
            child: align(child)?,
        },
        ScheduleTreeKind::Filter { filter, child } => ScheduleTreeKind::Filter {
            filter: filter.clone().align_params(model),
            child: align(child)?,
        },
        ScheduleTreeKind::Guard { guard, child } => ScheduleTreeKind::Guard {
            guard: guard.clone().align_params_to(model),
            child: align(child)?,
        },
        ScheduleTreeKind::Mark { mark, child } => ScheduleTreeKind::Mark {
            mark: mark.clone(),
            child: align(child)?,
        },
        ScheduleTreeKind::Sequence(children) | ScheduleTreeKind::Set(children) => {
            let children = children
                .iter()
                .map(|tree| aligned_tree(tree, model))
                .collect::<IslResult<_>>()?;
            if tree.kind() == ScheduleNodeKind::Sequence {
                ScheduleTreeKind::Sequence(children)
            } else {
                ScheduleTreeKind::Set(children)
            }
        }
        ScheduleTreeKind::Leaf => ScheduleTreeKind::Leaf,
    };
    Ok(ScheduleTree::new(kind))
}

impl Schedule {
    pub(crate) fn try_align_read_params(&self, model: &Space) -> IslResult<Self> {
        self.ctx().assert_same(model.ctx());
        aligned_tree(&self.0.root, model).map(Self::from_root)
    }
}
