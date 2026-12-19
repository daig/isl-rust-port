```compile_fail,E0599
fn old_at(fold: &isl::QPolynomialFold) {
    let _ = fold.at(0);
}
```

```compile_fail,E0599
fn old_piece(piecewise: &isl::PwQPolynomial) {
    let _ = piecewise.piece(0);
}
```

```compile_fail,E0599
fn old_fold_piece(piecewise_fold: &isl::PwQPolynomialFold) {
    let _ = piecewise_fold.piece(0);
}
```

```compile_fail,E0599
fn old_entry(union: &isl::UnionPwQPolynomial) {
    let _ = union.entry(0);
}
```

```compile_fail,E0599
fn old_fold_entry(union_fold: &isl::UnionPwQPolynomialFold) {
    let _ = union_fold.entry(0);
}
```
