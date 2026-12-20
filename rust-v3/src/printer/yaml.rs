use super::{Printer, YamlStyle, printer_action};
use crate::{IslError, IslResult};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum State {
    FirstKey,
    NextKey,
    Key,
    ValueStart,
    Value,
    FirstItem,
    NextItem,
    Item,
}

impl<S: crate::printer::sealed::Sink> Printer<S> {
    printer_action!(try_yaml_start_mapping, yaml_start_mapping, begin_mapping);
    printer_action!(try_yaml_end_mapping, yaml_end_mapping, finish_mapping);
    printer_action!(try_yaml_start_sequence, yaml_start_sequence, begin_sequence);
    printer_action!(try_yaml_end_sequence, yaml_end_sequence, finish_sequence);
    printer_action!(try_yaml_next, yaml_next, next_yaml);

    pub(super) fn enter_yaml(&mut self, end_of_line: bool) -> IslResult<()> {
        let Some(state) = self.state.yaml.last().copied() else {
            return Ok(());
        };
        let next = match state {
            State::ValueStart => {
                self.raw(if end_of_line { ":" } else { ": " })?;
                State::Value
            }
            State::FirstKey => State::Key,
            State::NextKey => {
                if self.state.style == YamlStyle::Flow {
                    self.raw(", ")?;
                } else {
                    self.finish_line()?;
                    self.begin_line()?;
                }
                State::Key
            }
            State::FirstItem | State::NextItem => {
                if self.state.style == YamlStyle::Block {
                    self.finish_line()?;
                    if state == State::NextItem {
                        self.adjust_indent(-2);
                    }
                    self.begin_line()?;
                    self.raw("- ")?;
                    self.adjust_indent(2);
                } else if state == State::NextItem {
                    self.raw(", ")?;
                }
                State::Item
            }
            _ => state,
        };
        *self.state.yaml.last_mut().expect("active YAML element") = next;
        Ok(())
    }

    pub(super) fn begin_mapping(&mut self) -> IslResult<()> {
        self.enter_yaml(self.state.style == YamlStyle::Block)?;
        if self.state.style == YamlStyle::Flow {
            self.raw("{ ")?;
        } else if self
            .state
            .yaml
            .last()
            .is_some_and(|state| *state != State::Item)
        {
            self.finish_line()?;
            self.adjust_indent(2);
            self.begin_line()?;
        }
        self.state.yaml.push(State::FirstKey);
        Ok(())
    }

    pub(super) fn finish_mapping(&mut self) -> IslResult<()> {
        let state = self.state.yaml.pop().ok_or_else(no_yaml)?;
        if self.state.style == YamlStyle::Flow {
            return self.raw(" }");
        }
        if state == State::FirstKey {
            self.raw("{}")?;
        }
        match self.state.yaml.last() {
            None => self.finish_line(),
            Some(State::Item) => Ok(()),
            Some(_) => {
                self.adjust_indent(-2);
                Ok(())
            }
        }
    }

    pub(super) fn begin_sequence(&mut self) -> IslResult<()> {
        self.enter_yaml(self.state.style == YamlStyle::Block)?;
        self.state.yaml.push(State::FirstItem);
        if self.state.style == YamlStyle::Flow {
            self.raw("[ ")?;
        }
        Ok(())
    }

    pub(super) fn finish_sequence(&mut self) -> IslResult<()> {
        let state = self.state.yaml.pop().ok_or_else(no_yaml)?;
        if self.state.style == YamlStyle::Flow {
            return self.raw(" ]");
        }
        if state == State::FirstItem {
            self.raw(if self.state.yaml.last() == Some(&State::Value) {
                " []"
            } else {
                "[]"
            })?;
        } else {
            self.adjust_indent(-2);
        }
        if self.state.yaml.is_empty() {
            self.finish_line()?;
        }
        Ok(())
    }

    pub(super) fn next_yaml(&mut self) -> IslResult<()> {
        let state = self.state.yaml.last_mut().ok_or_else(no_yaml)?;
        *state = match *state {
            State::Key => State::ValueStart,
            State::Value => State::NextKey,
            State::Item => State::NextItem,
            other => other,
        };
        Ok(())
    }

    pub(super) fn yaml_key(&mut self, key: &str) -> IslResult<()> {
        self.text(key)?;
        self.next_yaml()
    }
}

fn no_yaml() -> IslError {
    IslError::__Bridge("not in YAML construct".into())
}
