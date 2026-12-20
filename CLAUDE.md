# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Overview

This repository is the safe, pure-Rust port of **isl 0.27** (`#![forbid(unsafe_code)]`, Rust 2024 edition, `rust-version = "1.88"`, default features `["polynomial", "stream"]`).

The original C `isl 0.27` sources have been removed from the working tree (still available in git history before the promotion commit). All regression tests are now **100% standalone pure Rust**:
- Upstream `test_inputs/` fixtures live in `tests/fixtures/test_inputs/`.
- Recorded golden oracle snapshots live in `tests/fixtures/c_oracle_golden.tsv` (5,011 entries, zero C/`cc`/`gmp` dependencies).
- `tests/support/c_oracle.rs` performs pure-Rust golden-table lookups.

## Read Docs First

Before reading `src/`, start with the 3-layer AI reference manual:
1. **`docs/AI_INDEX.md`** — always-read overview: type lattice matrix, 3-tier complexity/error model, top 15 semantic gotchas, and task → chapter router.
2. **`docs/manual/01-*.md` … `11-*.md`** — deep task-oriented chapters (all Rust code examples are compiled & executed via `cargo test --doc`).
3. **`docs/api-ledger.md`** — complete machine-extracted public API signature catalog (120 items, 2,922 macro-expanded methods), locked against `rustdoc` by `tests/api_ledger.rs` (regenerate with `python3 scripts/gen_api_ledger.py` after any public API change).

For human readers:
- **`README.md`** — example-centric introduction and quickstart.
- **`docs/guide/README.md`** — progressive narrative manual (12 chapters + 3 appendices; all Rust examples verified via `cargo test --doc`).

## Common Verification Commands

```sh
cargo test --all-features
cargo test --no-default-features
cargo test --doc --all-features
cargo test --doc --no-default-features
cargo test --test api_ledger
cargo clippy --all-targets --all-features -- -D warnings
cargo clippy --all-targets --no-default-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features
cargo fmt --check
```

## Notes

- Because this crate may now evolve and diverge intentionally from upstream C `isl 0.27`, treat the golden snapshots in `tests/fixtures/c_oracle_golden.tsv` as standalone regression baselines; update specific entries deliberately when behavior changes intentionally.
- Never hand-edit `docs/api-ledger.md` — regenerate it with `python3 scripts/gen_api_ledger.py` after public API changes.
