use isl::{Context, Set, Val};
use std::rc::Rc;

struct ApplicationState {
    values: Vec<Val>,
    set: Option<Set>,
}

fn build(ctx: &Context) -> Result<ApplicationState, ()> {
    let space = ctx.set_space(0, 1);
    let values = [1, 2, 3].into_iter().map(|value| ctx.val(value)).collect();
    Ok(ApplicationState {
        values,
        set: Some(Set::universe(space)),
    })
}

fn preserve(state: ApplicationState) -> Rc<ApplicationState> {
    Rc::new(state)
}

fn main() {
    Context::with(|ctx| {
        let state = preserve(build(&ctx).unwrap());
        let _ = (state.values.iter().count(), state.set.as_ref());
    });
}
