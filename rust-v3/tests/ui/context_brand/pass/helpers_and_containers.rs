use isl::{Context, Set, SetSpace, Val};
use std::rc::Rc;

struct ApplicationState<'id> {
    values: Vec<Val<'id>>,
    set: Option<Set<'id>>,
}

fn build<'id>(ctx: &Context<'id>) -> Result<ApplicationState<'id>, ()> {
    let space = SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap();
    let values = [1, 2, 3].into_iter().map(|value| ctx.val(value)).collect();
    Ok(ApplicationState {
        values,
        set: Some(Set::universe(space)),
    })
}

fn preserve<'id>(state: ApplicationState<'id>) -> Rc<ApplicationState<'id>> {
    Rc::new(state)
}

fn main() {
    Context::with(|ctx| {
        let state = preserve(build(&ctx).unwrap());
        let _ = (state.values.iter().count(), state.set.as_ref());
    });
}
