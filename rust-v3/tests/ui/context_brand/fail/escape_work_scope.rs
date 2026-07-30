use isl::{Context, WorkBudget};

fn main() {
    let mut escaped = None;
    Context::with(|ctx| {
        ctx.with_work_budget(WorkBudget::new(1), |scope| {
            escaped = Some(scope);
        })
        .unwrap();
    });
    let _ = escaped;
}
