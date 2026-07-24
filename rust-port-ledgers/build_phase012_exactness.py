#!/usr/bin/env python3
"""Build the row-complete Phase 0-2 exactness audit from C graph evidence."""

from __future__ import annotations

import csv
from collections import defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO_ROOT = ROOT.parent
API_PATH = ROOT / "api.tsv"
NODE_PATH = REPO_ROOT / "c-dependency-map" / "symbol-nodes.tsv"
EDGE_PATH = REPO_ROOT / "c-dependency-map" / "symbol-edges.tsv"
OUTPUT_PATH = ROOT / "phase012_exactness.tsv"

COLUMNS = [
    "candidate_id",
    "original_phase",
    "classification",
    "target_phase",
    "c_implementation",
    "c_scc",
    "dependency_evidence",
    "rust_target",
    "verification",
    "surface",
    "approval",
    "rationale",
]

# These are the C implementation units owned by the first three Rust phases.
# Traversal stops at unrelated I/O/high-level units so an error-printing path
# cannot spuriously turn an intrinsic row into a solver dependency.
EARLY_C_UNITS = {
    "isl_aff",
    "isl_aff_map",
    "isl_constraint",
    "isl_ctx",
    "isl_dim_map",
    "isl_id",
    "isl_local_space",
    "isl_map",
    "isl_mat",
    "isl_point",
    "isl_reordering",
    "isl_seq",
    "isl_space",
    "isl_val",
    "isl_vec",
}

PHASE4_C_UNITS = {
    "basis_reduction_tab",
    "isl_affine_hull",
    "isl_coalesce",
    "isl_convex_hull",
    "isl_equalities",
    "isl_factorization",
    "isl_lp",
    "isl_map_simplify",
    "isl_map_subtract",
    "isl_morph",
    "isl_sample",
    "isl_tab",
}

# Optimized object extraction omits a few same-unit calls. Direct C-body
# review supplies these missing normalization/finalization dependencies.
MANUAL_PHASE4 = {
    "isl_basic_map_read_from_str": (
        "C parser lowering constructs and finalizes basic relations; exact behavior "
        "requires the Phase-4 normalization/finalization kernel"
    ),
    "isl_map_to_str": (
        "isl_map_to_str -> isl_printer_print_map -> isl_map_print_isl -> "
        "split_aff -> isl_basic_map_finalize; multi-piece formatting also calls "
        "isl_map_plain_unshifted_simple_hull"
    ),
    "isl_set_to_str": (
        "isl_set_to_str -> isl_printer_print_set -> isl_map_print_isl -> "
        "split_aff -> isl_basic_map_finalize; multi-piece formatting also calls "
        "isl_map_plain_unshifted_simple_hull"
    ),
    "isl_set_is_params": (
        "exact behavior distinguishes an isl parameter-domain space from a "
        "zero-dimensional set space; the current SetSpace representation cannot "
        "hold the former and depends on the rephased isl_set_from_params path"
    ),
}

# Deliberate changes to the C operation domain stay externally absent until
# the user explicitly approves the Rust contract.  Error/null/out-parameter
# translations that preserve the C operation's defined domain do not belong
# here.
API_REDESIGNS: dict[str, str] = {
    "isl_basic_map_get_div": (
        "C obtains the map-shaped local space and then calls "
        "isl_local_space_get_div, which rejects map spaces because isl_aff "
        "cannot represent a map-shaped domain. Rust had invented a successful "
        "wrapped-domain Aff result. That extension is removed; the C row has "
        "no callable Rust implementation pending explicit approval of a "
        "different fallible return contract or exclusion."
    ),
    "isl_ctx_set_max_operations": (
        "C mutates a persistent global limit over allocation and simplex-pivot "
        "events. Rust's lexical checkpoint budget counts different events and "
        "restores scope state, so it is a Rust-only facility, not an exact port. "
        "The C row has no callable implementation pending explicit approval of "
        "a redesign or exclusion."
    ),
}

# Exact-now rows accepted only after a durable row-specific C/Rust proof.
# The runner path is emitted into the row rationale and is independently
# checked by review_phase012_exactness.py.
VERIFIED_EXACT = {
    "isl_ctx_abort": "rust-port-audits/phase012-regressions/run.py",
    "isl_ctx_aborted": "rust-port-audits/phase012-regressions/run.py",
    "isl_ctx_alloc": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_alloc": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_get_ctx": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_get_hash": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_get_name": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_get_user": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_list_foreach_scc": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_id_read_from_str": "rust-port-audits/phase012-regressions/run.py",
    "isl_id_to_str": "rust-port-audits/phase012-regressions/run.py",
    "isl_local_space_add_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_local_space_drop_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_local_space_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_local_space_insert_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_aff_direct_sum": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_alloc": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_cols": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_concat": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_diagonal": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_from_row_vec": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_get_ctx": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_get_element_val": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_has_linearly_independent_rows": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_identity": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_initial_non_zero_cols": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_inverse_product": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_is_equal": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_left_hermite": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_lin_to_aff": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_normalize": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_normalize_row": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_product": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_rank": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_right_inverse": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_right_kernel": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_row_basis": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_row_basis_extension": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_rows": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_set_element_val": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_swap_cols": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_swap_rows": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_transpose": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_unimodular_complete": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_vec_concat": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_vec_inverse_product": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_vec_product": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_add_zero_cols": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_add_zero_rows": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_drop_cols": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_drop_rows": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_mat_insert_zero_cols": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_insert_zero_rows": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_mat_move_cols": "rust-port-audits/phase012-regressions/run.py",
    "isl_multi_id_plain_is_equal": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_id_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_multi_id_read_from_str": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_add_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_drop_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_multi_val_insert_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_involves_dims": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_is_equal": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_plain_is_equal": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_multi_val_read_from_str": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_get_bound": "rust-port-audits/phase012-regressions/run.py",
    "isl_options_get_coalesce_bounded_wrapping": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_get_coalesce_preserve_locals": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_get_gbr_only_first": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_get_pip_symmetry": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_get_schedule_algorithm": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_set_bound": "rust-port-audits/phase012-regressions/run.py",
    "isl_options_set_coalesce_bounded_wrapping": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_set_coalesce_preserve_locals": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_set_gbr_only_first": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_set_pip_symmetry": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_options_set_schedule_algorithm": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_printer_print_vec": "rust-port-audits/phase012-regressions/run.py",
    "isl_space_add_dims": "rust-port-audits/phase012-regressions/run.py",
    "isl_space_drop_dims": "rust-port-audits/phase012-regressions/run.py",
    "isl_space_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_space_insert_dims": "rust-port-audits/phase012-regressions/run.py",
    "isl_space_move_dims": "rust-port-audits/phase012-regressions/run.py",
    "isl_space_read_from_str": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_abs": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_abs_eq": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_add": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_ceil": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_div": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_eq": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_floor": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_gcd": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_gcdext": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_ge": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_get_abs_num_chunks": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_val_get_d": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_get_ctx": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_get_den_si": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_get_den_val": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_get_num_si": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_gt": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_infty": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_int_from_chunks": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_val_int_from_si": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_inv": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_divisible_by": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_val_is_infty": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_int": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_nan": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_neg": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_neginfty": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_negone": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_nonneg": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_nonpos": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_one": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_pos": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_rat": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_is_zero": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_le": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_lt": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_max": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_min": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_mod": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_mul": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_nan": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_ne": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_neg": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_neginfty": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_negone": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_one": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_pow2": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_read_from_str": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_sgn": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_sub": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_to_str": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_trunc": "rust-port-audits/phase012-regressions/run.py",
    "isl_val_zero": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_drop_els": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_dump": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_add": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_ceil": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_clr": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_cmp_element": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_concat": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_get_ctx": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_get_element_val": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_vec_is_equal": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_mat_product": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_neg": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_normalize": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_set_element_val": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_vec_set_val": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_size": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_sort": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_zero": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_zero_extend": "rust-port-audits/phase012-regressions/run.py",
    "isl_vec_insert_zero_els": (
        "rust-port-audits/phase012-regressions/run.py"
    ),
    "isl_vec_move_els": "rust-port-audits/phase012-regressions/run.py",
}

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_space_add_named_tuple_id_ui",
            "isl_space_add_param_id",
            "isl_space_add_unnamed_tuple_ui",
            "isl_space_align_params",
            "isl_space_alloc",
            "isl_space_can_curry",
            "isl_space_can_range_curry",
            "isl_space_can_uncurry",
            "isl_space_can_zip",
            "isl_space_curry",
            "isl_space_dim",
            "isl_space_domain",
            "isl_space_domain_factor_domain",
            "isl_space_domain_factor_range",
            "isl_space_domain_is_wrapping",
            "isl_space_domain_map",
            "isl_space_domain_product",
            "isl_space_domain_reverse",
            "isl_space_domain_wrapped_domain",
            "isl_space_domain_wrapped_range",
            "isl_space_drop_all_params",
            "isl_space_factor_domain",
            "isl_space_factor_range",
            "isl_space_find_dim_by_id",
            "isl_space_find_dim_by_name",
            "isl_space_flatten_domain",
            "isl_space_flatten_range",
            "isl_space_from_domain",
            "isl_space_from_range",
            "isl_space_get_ctx",
            "isl_space_get_dim_id",
            "isl_space_get_dim_name",
            "isl_space_get_domain_tuple_id",
            "isl_space_get_range_tuple_id",
            "isl_space_get_tuple_id",
            "isl_space_get_tuple_name",
            "isl_space_has_dim_id",
            "isl_space_has_dim_name",
            "isl_space_has_domain_tuple_id",
            "isl_space_has_equal_params",
            "isl_space_has_equal_tuples",
            "isl_space_has_range_tuple_id",
            "isl_space_has_tuple_id",
            "isl_space_has_tuple_name",
            "isl_space_is_domain",
            "isl_space_is_equal",
            "isl_space_is_map",
            "isl_space_is_params",
            "isl_space_is_product",
            "isl_space_is_range",
            "isl_space_is_set",
            "isl_space_is_wrapping",
            "isl_space_join",
            "isl_space_map_from_domain_and_range",
            "isl_space_map_from_set",
            "isl_space_params",
            "isl_space_params_alloc",
            "isl_space_product",
            "isl_space_range",
            "isl_space_range_curry",
            "isl_space_range_factor_domain",
            "isl_space_range_factor_range",
            "isl_space_range_is_wrapping",
            "isl_space_range_map",
            "isl_space_range_product",
            "isl_space_range_reverse",
            "isl_space_range_wrapped_domain",
            "isl_space_range_wrapped_range",
            "isl_space_reset_tuple_id",
            "isl_space_reset_user",
            "isl_space_reverse",
            "isl_space_set_alloc",
            "isl_space_set_dim_id",
            "isl_space_set_dim_name",
            "isl_space_set_domain_tuple_id",
            "isl_space_set_from_params",
            "isl_space_set_range_tuple_id",
            "isl_space_set_tuple_id",
            "isl_space_set_tuple_name",
            "isl_space_to_str",
            "isl_space_tuple_is_equal",
            "isl_space_uncurry",
            "isl_space_unit",
            "isl_space_unwrap",
            "isl_space_wrap",
            "isl_space_wrapped_reverse",
            "isl_space_zip",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_local_space_dim",
            "isl_local_space_domain",
            "isl_local_space_find_dim_by_name",
            "isl_local_space_flatten_domain",
            "isl_local_space_flatten_range",
            "isl_local_space_from_domain",
            "isl_local_space_from_space",
            "isl_local_space_get_ctx",
            "isl_local_space_get_div",
            "isl_local_space_get_dim_id",
            "isl_local_space_get_dim_name",
            "isl_local_space_get_space",
            "isl_local_space_has_dim_id",
            "isl_local_space_has_dim_name",
            "isl_local_space_intersect",
            "isl_local_space_is_equal",
            "isl_local_space_is_params",
            "isl_local_space_is_set",
            "isl_local_space_range",
            "isl_local_space_set_dim_id",
            "isl_local_space_set_dim_name",
            "isl_local_space_set_from_params",
            "isl_local_space_set_tuple_id",
            "isl_local_space_wrap",
            "isl_printer_print_local_space",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_multi_id_align_params",
            "isl_multi_id_factor_range",
            "isl_multi_id_flat_range_product",
            "isl_multi_id_flatten_range",
            "isl_multi_id_from_id_list",
            "isl_multi_id_from_range",
            "isl_multi_id_get_at",
            "isl_multi_id_get_ctx",
            "isl_multi_id_get_domain_space",
            "isl_multi_id_get_list",
            "isl_multi_id_get_space",
            "isl_multi_id_range_factor_domain",
            "isl_multi_id_range_factor_range",
            "isl_multi_id_range_is_wrapping",
            "isl_multi_id_range_product",
            "isl_multi_id_range_splice",
            "isl_multi_id_reset_user",
            "isl_multi_id_set_at",
            "isl_multi_id_size",
            "isl_multi_id_to_str",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_multi_val_add",
            "isl_multi_val_add_val",
            "isl_multi_val_align_params",
            "isl_multi_val_dim",
            "isl_multi_val_factor_range",
            "isl_multi_val_find_dim_by_id",
            "isl_multi_val_find_dim_by_name",
            "isl_multi_val_flat_range_product",
            "isl_multi_val_flatten_range",
            "isl_multi_val_from_range",
            "isl_multi_val_from_val_list",
            "isl_multi_val_get_at",
            "isl_multi_val_get_ctx",
            "isl_multi_val_get_dim_id",
            "isl_multi_val_get_domain_space",
            "isl_multi_val_get_list",
            "isl_multi_val_get_range_tuple_id",
            "isl_multi_val_get_space",
            "isl_multi_val_get_tuple_id",
            "isl_multi_val_get_tuple_name",
            "isl_multi_val_has_range_tuple_id",
            "isl_multi_val_has_tuple_id",
            "isl_multi_val_involves_nan",
            "isl_multi_val_is_zero",
            "isl_multi_val_max",
            "isl_multi_val_min",
            "isl_multi_val_mod_multi_val",
            "isl_multi_val_mod_val",
            "isl_multi_val_neg",
            "isl_multi_val_product",
            "isl_multi_val_project_domain_on_params",
            "isl_multi_val_range_factor_domain",
            "isl_multi_val_range_factor_range",
            "isl_multi_val_range_is_wrapping",
            "isl_multi_val_range_product",
            "isl_multi_val_range_splice",
            "isl_multi_val_reset_range_tuple_id",
            "isl_multi_val_reset_tuple_id",
            "isl_multi_val_reset_user",
            "isl_multi_val_scale_down_multi_val",
            "isl_multi_val_scale_down_val",
            "isl_multi_val_scale_multi_val",
            "isl_multi_val_scale_val",
            "isl_multi_val_set_at",
            "isl_multi_val_set_dim_id",
            "isl_multi_val_set_dim_name",
            "isl_multi_val_set_range_tuple_id",
            "isl_multi_val_set_tuple_id",
            "isl_multi_val_set_tuple_name",
            "isl_multi_val_size",
            "isl_multi_val_splice",
            "isl_multi_val_sub",
            "isl_multi_val_to_str",
            "isl_multi_val_zero",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_aff_add",
            "isl_aff_add_coefficient_val",
            "isl_aff_add_constant_val",
            "isl_aff_add_dims",
            "isl_aff_align_params",
            "isl_aff_ceil",
            "isl_aff_coefficient_sgn",
            "isl_aff_dim",
            "isl_aff_div",
            "isl_aff_domain_reverse",
            "isl_aff_drop_dims",
            "isl_aff_dump",
            "isl_aff_eval",
            "isl_aff_find_dim_by_name",
            "isl_aff_floor",
            "isl_aff_get_coefficient_val",
            "isl_aff_get_constant_val",
            "isl_aff_get_ctx",
            "isl_aff_get_denominator_val",
            "isl_aff_get_dim_name",
            "isl_aff_get_div",
            "isl_aff_get_domain_local_space",
            "isl_aff_get_domain_space",
            "isl_aff_get_local_space",
            "isl_aff_get_space",
            "isl_aff_insert_dims",
            "isl_aff_involves_dims",
            "isl_aff_involves_locals",
            "isl_aff_is_cst",
            "isl_aff_is_nan",
            "isl_aff_mod_val",
            "isl_aff_move_dims",
            "isl_aff_mul",
            "isl_aff_nan_on_domain",
            "isl_aff_nan_on_domain_space",
            "isl_aff_neg",
            "isl_aff_param_on_domain_space_id",
            "isl_aff_plain_is_equal",
            "isl_aff_plain_is_zero",
            "isl_aff_read_from_str",
            "isl_aff_scale_down_val",
            "isl_aff_scale_val",
            "isl_aff_set_coefficient_val",
            "isl_aff_set_constant_val",
            "isl_aff_set_dim_id",
            "isl_aff_set_dim_name",
            "isl_aff_set_tuple_id",
            "isl_aff_sub",
            "isl_aff_to_str",
            "isl_aff_val_on_domain",
            "isl_aff_val_on_domain_space",
            "isl_aff_var_on_domain",
            "isl_aff_zero_on_domain",
            "isl_aff_zero_on_domain_space",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_constraint_alloc_equality",
            "isl_constraint_alloc_inequality",
            "isl_constraint_cmp_last_non_zero",
            "isl_constraint_dim",
            "isl_constraint_dump",
            "isl_constraint_get_aff",
            "isl_constraint_get_bound",
            "isl_constraint_get_coefficient_val",
            "isl_constraint_get_constant_val",
            "isl_constraint_get_ctx",
            "isl_constraint_get_dim_name",
            "isl_constraint_get_div",
            "isl_constraint_get_local_space",
            "isl_constraint_get_space",
            "isl_constraint_involves_dims",
            "isl_constraint_is_div_constraint",
            "isl_constraint_is_equal",
            "isl_constraint_is_equality",
            "isl_constraint_is_lower_bound",
            "isl_constraint_is_upper_bound",
            "isl_constraint_negate",
            "isl_constraint_plain_cmp",
            "isl_constraint_set_coefficient_val",
            "isl_constraint_set_constant_val",
            "isl_equality_from_aff",
            "isl_inequality_from_aff",
            "isl_printer_print_constraint",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_point_dump",
            "isl_point_get_coordinate_val",
            "isl_point_get_ctx",
            "isl_point_get_multi_val",
            "isl_point_get_space",
            "isl_point_set_coordinate_val",
            "isl_point_to_str",
            "isl_point_zero",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_multi_aff_add",
            "isl_multi_aff_add_constant_multi_val",
            "isl_multi_aff_add_constant_val",
            "isl_multi_aff_add_dims",
            "isl_multi_aff_align_params",
            "isl_multi_aff_domain_reverse",
            "isl_multi_aff_drop_dims",
            "isl_multi_aff_find_dim_by_id",
            "isl_multi_aff_find_dim_by_name",
            "isl_multi_aff_floor",
            "isl_multi_aff_from_aff",
            "isl_multi_aff_from_aff_list",
            "isl_multi_aff_get_at",
            "isl_multi_aff_get_constant_multi_val",
            "isl_multi_aff_get_dim_id",
            "isl_multi_aff_get_domain_space",
            "isl_multi_aff_get_list",
            "isl_multi_aff_get_range_tuple_id",
            "isl_multi_aff_get_tuple_id",
            "isl_multi_aff_get_tuple_name",
            "isl_multi_aff_has_range_tuple_id",
            "isl_multi_aff_has_tuple_id",
            "isl_multi_aff_insert_dims",
            "isl_multi_aff_involves_dims",
            "isl_multi_aff_involves_locals",
            "isl_multi_aff_move_dims",
            "isl_multi_aff_neg",
            "isl_multi_aff_plain_cmp",
            "isl_multi_aff_project_out_map",
            "isl_multi_aff_reset_range_tuple_id",
            "isl_multi_aff_reset_tuple_id",
            "isl_multi_aff_reset_user",
            "isl_multi_aff_scale_down_multi_val",
            "isl_multi_aff_scale_down_val",
            "isl_multi_aff_scale_multi_val",
            "isl_multi_aff_scale_val",
            "isl_multi_aff_set_at",
            "isl_multi_aff_set_dim_id",
            "isl_multi_aff_set_dim_name",
            "isl_multi_aff_set_range_tuple_id",
            "isl_multi_aff_set_tuple_id",
            "isl_multi_aff_set_tuple_name",
            "isl_multi_aff_sub",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_basic_map_can_curry",
            "isl_basic_map_can_uncurry",
            "isl_basic_map_can_zip",
            "isl_basic_map_dim",
            "isl_basic_map_dump",
            "isl_basic_map_equalities_matrix",
            "isl_basic_map_find_dim_by_name",
            "isl_basic_map_foreach_constraint",
            "isl_basic_map_from_constraint",
            "isl_basic_map_get_ctx",
            "isl_basic_map_get_dim_name",
            "isl_basic_map_get_local_space",
            "isl_basic_map_get_space",
            "isl_basic_map_get_tuple_name",
            "isl_basic_map_has_defining_equality",
            "isl_basic_map_has_dim_id",
            "isl_basic_map_inequalities_matrix",
            "isl_basic_map_involves_dims",
            "isl_basic_map_is_rational",
            "isl_basic_map_nat_universe",
            "isl_basic_map_plain_get_val_if_fixed",
            "isl_basic_map_plain_is_empty",
            "isl_basic_map_plain_is_universe",
            "isl_basic_map_to_str",
            "isl_basic_map_total_dim",
            "isl_basic_map_union",
            "isl_basic_set_dim",
            "isl_basic_set_dump",
            "isl_basic_set_equalities_matrix",
            "isl_basic_set_foreach_constraint",
            "isl_basic_set_from_constraint",
            "isl_basic_set_get_ctx",
            "isl_basic_set_get_dim_id",
            "isl_basic_set_get_dim_name",
            "isl_basic_set_get_div",
            "isl_basic_set_get_local_space",
            "isl_basic_set_get_space",
            "isl_basic_set_get_tuple_name",
            "isl_basic_set_has_defining_equality",
            "isl_basic_set_has_defining_inequalities",
            "isl_basic_set_inequalities_matrix",
            "isl_basic_set_involves_dims",
            "isl_basic_set_is_rational",
            "isl_basic_set_is_wrapping",
            "isl_basic_set_nat_universe",
            "isl_basic_set_plain_is_empty",
            "isl_basic_set_plain_is_equal",
            "isl_basic_set_plain_is_universe",
            "isl_basic_set_to_str",
            "isl_basic_set_total_dim",
            "isl_basic_set_union",
        )
    }
)

VERIFIED_EXACT.update(
    {
        symbol: "rust-port-audits/phase012-regressions/run.py"
        for symbol in (
            "isl_map_can_curry",
            "isl_map_can_range_curry",
            "isl_map_can_uncurry",
            "isl_map_can_zip",
            "isl_map_dim",
            "isl_map_domain_is_wrapping",
            "isl_map_dump",
            "isl_map_empty",
            "isl_map_find_dim_by_id",
            "isl_map_find_dim_by_name",
            "isl_map_from_basic_map",
            "isl_map_get_ctx",
            "isl_map_get_dim_id",
            "isl_map_get_dim_name",
            "isl_map_get_domain_tuple_id",
            "isl_map_get_range_tuple_id",
            "isl_map_get_space",
            "isl_map_get_tuple_id",
            "isl_map_get_tuple_name",
            "isl_map_has_dim_id",
            "isl_map_has_dim_name",
            "isl_map_has_domain_tuple_id",
            "isl_map_has_equal_space",
            "isl_map_has_range_tuple_id",
            "isl_map_has_tuple_id",
            "isl_map_has_tuple_name",
            "isl_map_involves_dims",
            "isl_map_is_product",
            "isl_map_nat_universe",
            "isl_map_plain_get_val_if_fixed",
            "isl_map_plain_is_empty",
            "isl_map_plain_is_single_valued",
            "isl_map_plain_is_universe",
            "isl_map_range_is_wrapping",
            "isl_set_dim",
            "isl_set_dim_has_any_lower_bound",
            "isl_set_dim_has_any_upper_bound",
            "isl_set_dim_has_lower_bound",
            "isl_set_dim_has_upper_bound",
            "isl_set_dim_is_bounded",
            "isl_set_dump",
            "isl_set_empty",
            "isl_set_find_dim_by_id",
            "isl_set_find_dim_by_name",
            "isl_set_from_basic_set",
            "isl_set_get_ctx",
            "isl_set_get_dim_id",
            "isl_set_get_dim_name",
            "isl_set_get_plain_multi_val_if_fixed",
            "isl_set_get_space",
            "isl_set_get_tuple_id",
            "isl_set_get_tuple_name",
            "isl_set_has_dim_id",
            "isl_set_has_dim_name",
            "isl_set_has_equal_space",
            "isl_set_has_tuple_id",
            "isl_set_has_tuple_name",
            "isl_set_involves_dims",
            "isl_set_involves_locals",
            "isl_set_is_box",
            "isl_set_is_wrapping",
            "isl_set_nat_universe",
            "isl_set_plain_cmp",
            "isl_set_plain_get_val_if_fixed",
            "isl_set_plain_is_empty",
            "isl_set_plain_is_universe",
        )
    }
)

# Any row listed here remains quarantined until its intrinsic Phase 0-2
# implementation is corrected and receives a row-specific C/Rust proof.
KNOWN_DIVERGENT_EXACT: set[str] = set()


def read_tsv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))


def shortest_phase4_path(
    root: str,
    nodes: dict[str, dict[str, str]],
    edges: dict[str, set[str]],
) -> list[str] | None:
    queue = deque([root])
    parent: dict[str, str | None] = {root: None}
    while queue:
        symbol = queue.popleft()
        for dependency in sorted(edges.get(symbol, ())):
            if dependency in parent:
                continue
            parent[dependency] = symbol
            unit = nodes.get(dependency, {}).get("translation_unit")
            if unit in PHASE4_C_UNITS:
                path = [dependency]
                while parent[path[-1]] is not None:
                    path.append(parent[path[-1]])  # type: ignore[arg-type]
                return list(reversed(path))
            if unit in EARLY_C_UNITS:
                queue.append(dependency)
    return None


def main() -> None:
    api_rows = [
        row
        for row in read_tsv(API_PATH)
        if row["status"] == "SUPPORTED" and row["phase"] in {"0", "1", "2"}
    ]
    nodes = {row["symbol"]: row for row in read_tsv(NODE_PATH)}
    edges: dict[str, set[str]] = defaultdict(set)
    for row in read_tsv(EDGE_PATH):
        edges[row["consumer"]].add(row["dependency"])

    output: list[dict[str, str]] = []
    for row in sorted(api_rows, key=lambda item: (int(item["phase"]), item["candidate_id"])):
        symbol = row["candidate_id"]
        node = nodes.get(symbol)
        if node is None:
            raise RuntimeError(f"{symbol}: missing from C symbol graph")
        unit = node["translation_unit"]
        path = shortest_phase4_path(symbol, nodes, edges)
        manual = MANUAL_PHASE4.get(symbol)

        if symbol in API_REDESIGNS:
            classification = "api-redesign"
            target_phase = "4" if path or manual else row["phase"]
            dependency = (
                " -> ".join(path)
                if path
                else manual or f"intrinsic {unit} implementation"
            )
            verification = "approval-pending"
            surface = "absent"
            approval = "pending"
            rationale = API_REDESIGNS[symbol]
        elif path or manual:
            classification = "rephased"
            target_phase = "4"
            dependency = " -> ".join(path) if path else manual or ""
            verification = "c-dependency-confirmed"
            surface = "absent"
            approval = "not-applicable"
            rationale = (
                "The exact C body reaches the Phase-4 normalization, equality, "
                "sampling, or tableau kernel; Phase 2 may not expose a substitute."
            )
        else:
            classification = "exact-now"
            target_phase = row["phase"]
            dependency = (
                f"intrinsic implementation in {unit}; no path through the Phase 0-2 "
                "C implementation units reaches a Phase-4 kernel unit"
            )
            if symbol in VERIFIED_EXACT:
                verification = "verified"
            elif symbol in KNOWN_DIVERGENT_EXACT:
                verification = "divergent"
            else:
                verification = "row-proof-required"
            surface = "quarantined" if row["phase"] == "2" else "callable"
            approval = "not-applicable"
            if symbol in VERIFIED_EXACT:
                rationale = (
                    f"Row-specific branch differential proof={VERIFIED_EXACT[symbol]}; "
                    "the retained Rust operation matches the C row."
                )
            else:
                rationale = (
                    "The exact behavior belongs to the original phase, but callable "
                    "status is accepted only after row-specific C/Rust proof."
                )

        output.append(
            {
                "candidate_id": symbol,
                "original_phase": row["phase"],
                "classification": classification,
                "target_phase": target_phase,
                "c_implementation": f"{unit}.c",
                "c_scc": node["scc"],
                "dependency_evidence": dependency,
                "rust_target": f"{row['target_type']}::{row['target_item']}",
                "verification": verification,
                "surface": surface,
                "approval": approval,
                "rationale": rationale,
            }
        )

    with OUTPUT_PATH.open("w", encoding="utf-8", newline="") as destination:
        writer = csv.DictWriter(
            destination, fieldnames=COLUMNS, delimiter="\t", lineterminator="\n"
        )
        writer.writeheader()
        writer.writerows(output)


if __name__ == "__main__":
    main()
