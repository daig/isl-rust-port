use super::{Printer, YamlStyle, objects::printable};
use crate::{
    ExecutionOrder, FixedBox, IslResult, Schedule, ScheduleConstraints, ScheduleNode,
    ScheduleNodeView, UnionAccessInfo, UnionFlow,
};

printable!(
    FixedBox,
    try_print_fixed_box,
    print_fixed_box,
    write_fixed_box
);
printable!(Schedule, try_print_schedule, print_schedule, write_schedule);
printable!(
    ScheduleNode,
    try_print_schedule_node,
    print_schedule_node,
    write_schedule_node,
    YamlStyle::Block
);
printable!(
    ScheduleConstraints,
    try_print_schedule_constraints,
    print_schedule_constraints,
    write_schedule_constraints
);
printable!(
    UnionAccessInfo,
    try_print_union_access_info,
    print_union_access_info,
    write_union_access_info
);
printable!(
    UnionFlow,
    try_print_union_flow,
    print_union_flow,
    write_union_flow
);

impl<S: crate::printer::sealed::Sink> Printer<S> {
    fn quoted_field<T>(
        &mut self,
        key: &str,
        value: &T,
        print: fn(&mut Self, &T) -> IslResult<()>,
    ) -> IslResult<()> {
        self.yaml_key(key)?;
        self.text("\"")?;
        print(self, value)?;
        self.text("\"")?;
        self.next_yaml()
    }

    fn write_fixed_box(&mut self, value: &FixedBox) -> IslResult<()> {
        self.begin_mapping()?;
        self.quoted_field("offset", value.offset(), Self::write_multi_aff)?;
        self.quoted_field("size", value.size(), Self::write_multi_val)?;
        self.finish_mapping()
    }

    fn write_schedule_constraints(&mut self, value: &ScheduleConstraints) -> IslResult<()> {
        self.begin_mapping()?;
        self.quoted_field("domain", value.domain(), Self::write_union_set)?;
        if !value.context().plain_is_universe() {
            self.quoted_field("context", value.context(), Self::write_set)?;
        }
        for (key, map) in [
            ("validity", value.validity()),
            ("proximity", value.proximity()),
            ("coincidence", value.coincidence()),
            ("condition", value.condition()),
            ("conditional_validity", value.conditional_validity()),
        ] {
            if !map.plain_is_empty() {
                self.quoted_field(key, map, Self::write_union_map)?;
            }
        }
        self.finish_mapping()
    }

    fn write_union_access_info(&mut self, value: &UnionAccessInfo) -> IslResult<()> {
        self.begin_mapping()?;
        self.quoted_field("sink", value.sink(), Self::write_union_map)?;
        for (key, map) in [
            ("must_source", value.must_source()),
            ("may_source", value.may_source()),
            ("kill", value.kill()),
        ] {
            if !map.try_is_empty()? {
                self.quoted_field(key, map, Self::write_union_map)?;
            }
        }
        match value.execution_order() {
            ExecutionOrder::ScheduleMap(map) => {
                self.quoted_field("schedule_map", map, Self::write_union_map)?;
            }
            ExecutionOrder::Schedule(schedule) => {
                self.yaml_key("schedule")?;
                self.write_schedule(schedule)?;
                self.next_yaml()?;
            }
        }
        self.finish_mapping()
    }

    fn write_union_flow(&mut self, value: &UnionFlow) -> IslResult<()> {
        self.begin_mapping()?;
        for (key, map) in [
            ("must_dependence", value.full_must_dependence()),
            ("may_dependence", value.full_may_dependence()),
            ("must_no_source", value.must_no_source()),
            ("may_no_source", value.may_no_source()),
        ] {
            self.quoted_field(key, map, Self::write_union_map)?;
        }
        self.finish_mapping()
    }

    fn write_schedule(&mut self, value: &Schedule) -> IslResult<()> {
        self.schedule_tree(&value.root(), None)
    }

    fn write_schedule_node(&mut self, node: &ScheduleNode) -> IslResult<()> {
        let mut cursor = node.clone();
        let mut path = Vec::with_capacity(node.depth());
        if self.state.style == YamlStyle::Block {
            while cursor.has_parent() {
                self.ctx().check_tick()?;
                path.push(cursor.child_position());
                cursor = cursor.parent();
            }
            path.reverse();
        } else {
            cursor = cursor.root();
        }
        self.schedule_tree(
            &cursor,
            (self.state.style == YamlStyle::Block).then_some(path.as_slice()),
        )
    }

    fn schedule_tree(&mut self, node: &ScheduleNode, path: Option<&[usize]>) -> IslResult<()> {
        self.ctx().check_tick()?;
        self.begin_mapping()?;
        if path == Some(&[]) {
            self.text("# YOU ARE HERE")?;
            self.finish_line()?;
            self.begin_line()?;
        }
        let sequence = match node.view() {
            ScheduleNodeView::Sequence | ScheduleNodeView::Set => {
                self.yaml_key(if matches!(node.view(), ScheduleNodeView::Sequence) {
                    "sequence"
                } else {
                    "set"
                })?;
                true
            }
            view => {
                self.schedule_fields(view)?;
                false
            }
        };
        let n = node.explicit_child_count();
        if n == 0 {
            if path.is_some_and(|path| !path.is_empty()) {
                self.yaml_key("child")?;
                self.schedule_tree(&node.child_at(0), Some(&[]))?;
                self.next_yaml()?;
            }
            return self.finish_mapping();
        }
        if sequence {
            self.begin_sequence()?;
        } else {
            self.yaml_key("child")?;
        }
        for i in 0..n {
            let descendant = path
                .and_then(|path| path.split_first())
                .and_then(|(&first, tail)| (first == i).then_some(tail));
            self.schedule_tree(&node.child_at(i), descendant)?;
            self.next_yaml()?;
        }
        if sequence {
            self.finish_sequence()?;
        }
        self.finish_mapping()
    }

    fn schedule_fields(&mut self, view: ScheduleNodeView<'_>) -> IslResult<()> {
        match view {
            ScheduleNodeView::Leaf => self.yaml_key("leaf"),
            ScheduleNodeView::Context(context) => {
                self.quoted_field("context", context, Self::write_set)
            }
            ScheduleNodeView::Domain(domain) => {
                self.quoted_field("domain", domain, Self::write_union_set)
            }
            ScheduleNodeView::Expansion {
                contraction,
                expansion,
            } => {
                self.quoted_field("contraction", contraction, Self::write_union_pw_multi_aff)?;
                self.quoted_field("expansion", expansion, Self::write_union_map)
            }
            ScheduleNodeView::Extension(extension) => {
                self.quoted_field("extension", extension, Self::write_union_map)
            }
            ScheduleNodeView::Filter(filter) => {
                self.quoted_field("filter", filter, Self::write_union_set)
            }
            ScheduleNodeView::Guard(guard) => self.quoted_field("guard", guard, Self::write_set),
            ScheduleNodeView::Mark(mark) => {
                self.quoted_field("mark", &mark.name().unwrap_or(""), |p, name| p.text(name))
            }
            ScheduleNodeView::Band {
                partial_schedule,
                permutable,
                coincident,
                ast_build_options,
                ..
            } => {
                self.quoted_field("schedule", partial_schedule, Self::write_multi_union_pw_aff)?;
                if permutable {
                    self.yaml_key("permutable")?;
                    self.small_int(1)?;
                    self.next_yaml()?;
                }
                if coincident.contains(&true) {
                    self.yaml_key("coincident")?;
                    let style = self.state.style;
                    self.state.style = YamlStyle::Flow;
                    self.begin_sequence()?;
                    for &flag in coincident {
                        self.small_int(i32::from(flag))?;
                        self.next_yaml()?;
                    }
                    self.finish_sequence()?;
                    self.state.style = style;
                    self.next_yaml()?;
                }
                if !ast_build_options.try_is_empty()? {
                    self.quoted_field("options", ast_build_options, Self::write_union_set)?;
                }
                Ok(())
            }
            ScheduleNodeView::Sequence | ScheduleNodeView::Set => unreachable!(),
        }
    }
}
