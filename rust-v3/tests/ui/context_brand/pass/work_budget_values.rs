use isl::{BudgetExceeded, WorkBudget, WorkScopeError};

fn assert_send_sync<T: Send + Sync>() {}

fn main() {
    assert_send_sync::<WorkBudget>();
    assert_send_sync::<BudgetExceeded>();
    assert_send_sync::<WorkScopeError<&'static str>>();

    let budget = WorkBudget::new(7);
    assert_eq!(budget.limit(), 7);
}
