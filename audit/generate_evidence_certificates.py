"""Deterministic machine-verifiable evidence certificate exporter (zero src/ imports).

Runs the full 4-Pillar verification suite from `standalone_height5_audit.py` and writes
structured JSON/CSV certificate artifacts into `publication/frankl-height5-proof/certificates/`:
  - environment_manifest.json
  - farkas_certificates.json
  - pillar3_analytic_table.json
  - pillar4_soundness_controls.json
  - pillar4_68_shards_dual_solver.json
  - pillar4_68_shards_summary.csv

Dependencies: ONLY Python stdlib + sympy + z3 + ortools (ZERO imports from src/).
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import platform
import sys
import time
from pathlib import Path
from typing import Any

import sympy as sp
import z3
from ortools.sat.python import cp_model

AUDIT_DIR = Path(__file__).resolve().parent
PKG_ROOT = AUDIT_DIR.parent
CERT_DIR = PKG_ROOT / "certificates"
if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import standalone_height5_audit as sa  # noqa: E402


PILLAR1_LABELS = [
    ("p1_01_n32a", "Lemma 1.2 (N32a: D_q* = empty, w >= r+1)"),
    ("p1_02_ft", "Lemma 1.3(1) (s_ft: min-g nonfull pair is all_FT)"),
    ("p1_03_sm1_00_ge2", "Lemma 1.3(2) (s_m1 EQ with s0 >= 2)"),
    ("p1_04_sm1_00_le1", "Lemma 1.3(2) (s_m1 EQ with s0 <= 1)"),
    ("p1_05_sm1_01", "Lemma 1.3(2) (s_m1 branch (b12=0, b21=1))"),
    ("p1_06_sm1_10", "Lemma 1.3(2) (s_m1 branch (b12=1, b21=0))"),
    ("p1_07_sm1_11", "Lemma 1.3(2) (s_m1 branch (b12=1, b21=1))"),
    ("p1_08_sind_11", "Lemma 1.4 (s_ind branch (b12=1, b21=1), k >= 4)"),
    ("p1_09_sind_01", "Lemma 1.4 (s_ind branch (b12=0, b21=1), k >= 4)"),
    ("p1_10_sind_10_disj1", "Lemma 1.4 (s_ind branch (b12=1, b21=0) disjunct 1, k >= 4)"),
    ("p1_11_sind_10_disj2", "Lemma 1.4 (s_ind branch (b12=1, b21=0) disjunct 2, k >= 4)"),
]

PILLAR2_LABELS = [
    ("p2_01_k6_case0_r0", "Lemma 2.1 (|K| >= 6, Case 0: r' = 0)"),
    ("p2_02_k6_case1_z0_ge2", "Lemma 2.1 (|K| >= 6, Case 1: r' >= 1, z0 >= 2)"),
    ("p2_03_k6_case2_zwt1_ge2", "Lemma 2.1 (|K| >= 6, Case 2: r' >= 1, z0 <= 1, z_{0} >= 2)"),
    ("p2_04_k6_case3_match0", "Lemma 2.1 (|K| >= 6, Case 3: r' >= 1, heavy matching |M| = 0)"),
    ("p2_05_k6_case4_match1", "Lemma 2.1 (|K| >= 6, Case 4: r' >= 1, heavy matching |M| = 1)"),
    ("p2_06_k6_case5_match2", "Lemma 2.1 (|K| >= 6, Case 5: r' >= 1, heavy matching |M| = 2)"),
    ("p2_07_k6_case6_match3", "Lemma 2.1 (|K| >= 6, Case 6: r' >= 1, heavy matching |M| = 3)"),
    ("p2_08_k5_case2a_r0", "Lemma 2.2 (|K| = 5, Case 2.A: r = 0)"),
    ("p2_09_k5_case2b_zwt1_ge2", "Lemma 2.2 (|K| = 5, Case 2.B: r >= 1, z_{0} >= 2)"),
]


def _write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=False) + "\n", encoding="utf-8", newline="\n")


def _export_farkas_and_run_p1_p2() -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    captured: list[dict[str, Any]] = []
    orig_assert = sa._assert_farkas_certificate

    def _recording_assert(
        terms: list[tuple[sp.Expr | int, sp.Expr, str]],
        nonneg_vars: list[sp.Symbol],
        shifts: list[tuple[sp.Symbol, int]],
    ) -> int:
        val = orig_assert(terms, nonneg_vars, shifts)
        d_map = {sym: sp.Symbol(f"d_{sym.name}") for sym, _ in shifts}
        shift_map = {sym: base + d_map[sym] for sym, base in shifts}
        comb_ge0 = sum((sp.sympify(lam) * sp.sympify(expr) for lam, expr, _ in terms), sp.Integer(0))
        neg_shifted = sp.expand((-comb_ge0).subs(shift_map))
        captured.append(
            {
                "origin_constant": val,
                "nonneg_vars": [s.name for s in nonneg_vars],
                "shifts": [{"symbol": sym.name, "base": base, "shifted_symbol": f"d_{sym.name}"} for sym, base in shifts],
                "term_count": len(terms),
                "terms": [
                    {
                        "kind": kind,
                        "multiplier": str(sp.expand(lam)),
                        "expression": str(sp.expand(expr)),
                    }
                    for lam, expr, kind in terms
                ],
                "expanded_neg_comb_shifted": str(neg_shifted),
            }
        )
        return val

    sa._assert_farkas_certificate = _recording_assert
    try:
        p1_res = sa.verify_pillar1_nonfull_extinction()
        assert len(captured) == len(PILLAR1_LABELS)
        p2_res = sa.verify_pillar2_k_ge_5_extinction()
        assert len(captured) == len(PILLAR1_LABELS) + len(PILLAR2_LABELS)
    finally:
        sa._assert_farkas_certificate = orig_assert

    all_labels = PILLAR1_LABELS + PILLAR2_LABELS
    labeled_certs = []
    for (cid, desc), entry in zip(all_labels, captured, strict=True):
        labeled_certs.append({"certificate_id": cid, "theorem_reference": desc, **entry})

    # Also record Lemma 2.2 Case 2.C (exact sandwich identity) and Pillar 2/3 SymPy polynomials
    rs5 = sp.Symbol("r")
    zf5 = [sp.Symbol(f"zf5_{p}") for p in range(32)]
    bal5 = [sum((1 if ((p >> i) & 1) else -1) * zf5[p] for p in range(32)) for i in range(5)]
    overlap_pairs = [
        (p, q)
        for p in range(32)
        if p.bit_count() == 2
        for q in range(p + 1, 32)
        if q.bit_count() == 2 and (p & q).bit_count() == 1
    ]
    sum_n20_overlap = sum(zf5[p | q] - zf5[p] - zf5[q] + rs5 + 1 for p, q in overlap_pairs)
    all_positive_slacks = (
        30 * (1 - zf5[0])
        + 18 * sum(1 - zf5[1 << i] for i in range(5))
        + 3 * sum(zf5[p] - 1 for p in range(32) if p.bit_count() == 3)
        + 18 * sum(zf5[p] - 1 for p in range(32) if p.bit_count() == 4)
        + 30 * (zf5[31] - (rs5 + 1))
        + sum_n20_overlap
    )
    assert sp.expand(6 * sum(bal5) - all_positive_slacks) == 0

    r_s, a, d, u = sp.symbols("r a d u")
    M = r_s**2 / 2 - r_s + 7
    k5_even_poly = [int(c) for c in sp.Poly(sp.expand((27 * 4 * M * (M - r_s) - 16 * r_s**3).subs(r_s, 2 + u)), u).all_coeffs()]
    b = r_s - a + d
    L = r_s**2 - 8 * r_s + 4 * r_s * d
    P = sp.expand(L * (L - 8 * b) - 64 * a * (a - 1) * b)
    poly_d = sp.Poly(P, d)
    c0, c1, c2 = poly_d.nth(0), poly_d.nth(1), poly_d.nth(2)
    L0 = r_s**2 - 8 * r_s
    c0_lb = sp.expand(27 * L0 * (L0 - 8 * r_s) - 256 * r_s**3)
    coeffs_c0 = [int(c) for c in sp.Poly(sp.expand(c0_lb.subs(r_s, 30 + u)), u).all_coeffs()]
    coeffs_c1_1 = [int(c) for c in sp.Poly(sp.expand(c1.subs(a, 1).subs(r_s, 30 + u)), u).all_coeffs()]
    coeffs_c1_r = [int(c) for c in sp.Poly(sp.expand(c1.subs(a, r_s).subs(r_s, 30 + u)), u).all_coeffs()]

    farkas_doc = {
        "certificate_count": len(labeled_certs),
        "pillar1_origin_constants": p1_res["origin_constants"],
        "pillar2_k6_origin_constants": [e["origin_constant"] for e in captured[11:18]],
        "pillar2_k5_origin_constants": [e["origin_constant"] for e in captured[18:20]],
        "structurally_bound_farkas_certificates": labeled_certs,
        "exact_sympy_identities": {
            "lemma_2_2_case_2c_sandwich": {
                "overlap_pair_count": len(overlap_pairs),
                "identity": "6*sum(bal5) - (30*(1-zf5_0) + 18*sum(1-zf5_wt1) + 3*sum(zf5_wt3-1) + 18*sum(zf5_wt4-1) + 30*(zf5_31-r-1) + sum_30_n20a) == 0",
                "forced_edge_relation": "2*z_e == r + 2 (eliminating all odd r >= 1), t == 3*r + 16",
            },
            "lemma_2_2_even_r_polynomial_r_eq_2_plus_u": {
                "expression": "27*4*M(r)*(M(r)-r) - 16*r^3 at r = 2 + u",
                "descending_u_coeffs": k5_even_poly,
                "all_positive": all(c > 0 for c in k5_even_poly),
            },
            "pillar3_r_ge_30_polynomials_r_eq_30_plus_u": {
                "c2_d": str(sp.simplify(c2)),
                "d2_c1_da2": int(sp.diff(c1, a, 2)),
                "c0_lb_descending_u_coeffs": coeffs_c0,
                "c1_at_a_eq_1_descending_u_coeffs": coeffs_c1_1,
                "c1_at_a_eq_r_descending_u_coeffs": coeffs_c1_r,
            },
        },
    }
    return farkas_doc, p1_res, p2_res


def _export_pillar3() -> tuple[dict[str, Any], dict[str, Any]]:
    p3_res = sa.verify_pillar3_r_ge_24_analytic()

    ic_table = []
    for rv in (4, 5):
        for zv in range(1, 1 + rv + (rv * (rv - 1)) // 2 + 1):
            ex = sa._exact_max_sigma_ic_cpsat(rv, zv)
            ub = sa.sigma_h3_ic_ub(rv, zv)
            ic_table.append(
                {
                    "r": rv,
                    "z": zv,
                    "exact_cpsat_max_sigma": ex,
                    "sigma_h3_ic_ub": ub,
                    "surplus_16_delta_ub": 16 * ub - 8 * rv * zv,
                    "r_sq": rv * rv,
                }
            )

    u7_n, rm4_n = 127, 15
    fam_rho1 = sa.union_closure(
        [7, 15, 31, 63, rm4_n << 3]
        + [((rm4_n ^ (1 << u)) << 3) for u in range(4)]
        + [u7_n ^ 1, u7_n ^ 2, u7_n ^ 4, u7_n ^ 3, u7_n ^ 5, u7_n ^ 6]
    )
    sa._assert_structural_n35b_family(fam_rho1, 7, 3, expected_rho_c=1)
    bar_fk_rho1 = [(u7_n ^ a) >> 3 for a in fam_rho1 if (a & 7) == 7]

    fam_rho2 = sa.union_closure([3, 12, 25, 26, 49, 50, 52, 56, 120])
    sa._assert_structural_n35b_family(fam_rho2, 7, 3, expected_rho_c=2)
    bar_fk_rho2 = [(u7_n ^ a) >> 3 for a in fam_rho2 if (a & 7) == 7]

    def _min_dxy(fam: list[int], s_crit: int) -> int:
        return min(
            sum(1 for m in fam if (m & ((1 << a) | (1 << b))) == 0)
            for a in range(s_crit)
            for b in range(a + 1, s_crit)
        )

    neg_controls = [
        {
            "name": "fam_rho1",
            "n": 7,
            "s_crit": 3,
            "r": 4,
            "poset_height": sa.poset_height(fam_rho1),
            "exact_rho_c": sa.exact_rho_c(fam_rho1, 7),
            "min_d_xy": _min_dxy(fam_rho1, 3),
            "family_size": len(fam_rho1),
            "z_K": len(bar_fk_rho1),
            "sigma_bar_F_K": sum(x.bit_count() for x in bar_fk_rho1),
            "sigma_top_fiber_ub": sa.sigma_top_fiber_ub(4, len(bar_fk_rho1)),
            "bitmasks": fam_rho1,
        },
        {
            "name": "fam_rho2",
            "n": 7,
            "s_crit": 3,
            "r": 4,
            "poset_height": sa.poset_height(fam_rho2),
            "exact_rho_c": sa.exact_rho_c(fam_rho2, 7),
            "min_d_xy": _min_dxy(fam_rho2, 3),
            "family_size": len(fam_rho2),
            "z_K": len(bar_fk_rho2),
            "sigma_bar_F_K": sum(x.bit_count() for x in bar_fk_rho2),
            "sigma_top_fiber_ub": sa.sigma_top_fiber_ub(4, len(bar_fk_rho2)),
            "bitmasks": fam_rho2,
        },
    ]

    p3_doc = {
        "exact_r24_to_29_max_8_sum_delta": [{"r": rv, "max_8_sum_delta": p3_res["exact_r24_29"][rv]} for rv in range(24, 30)],
        "lemma_3_1_ic_r4_r5_exhaustive_validation": ic_table,
        "lemma_3_2_rho_c_negative_controls": neg_controls,
    }
    return p3_doc, p3_res


def _export_pillar4() -> tuple[dict[str, Any], dict[str, Any], list[dict[str, Any]], dict[str, Any]]:
    t_all0 = time.time()

    def _eval_witness(name: str, fam: list[int], n: int, mode: str, expected_status_name: str, expected_rho_c: int, description: str) -> dict[str, Any]:
        s_crit = 3 if mode == "K_eq_3" else 4
        km = (1 << s_crit) - 1
        sa._assert_structural_n35b_family(fam, n, s_crit, expected_rho_c=expected_rho_c)
        zf_val = [sum(1 for a in fam if (a & km) == p) for p in range(1 << s_crit)]
        avoid_exact = sum(len(fam) - sum(1 for a in fam if (a >> u) & 1) for u in range(s_crit, n))
        min_dxy = min(
            sum(1 for m in fam if (m & ((1 << a) | (1 << b))) == 0)
            for a in range(s_crit)
            for b in range(a + 1, s_crit)
        )
        zm, zf, t_v = sa.build_minimal_fulltop_model(
            n, 1, len(fam) + 1, mode, avoid_lb_expr=avoid_exact, enforce_counterexample_balance=False
        )
        for p, v in enumerate(zf_val):
            zm.Add(zf[p] == v)
        zm.Add(t_v == max(1, len(fam) // 2))
        sol = cp_model.CpSolver()
        st = sol.Solve(zm)
        st_name = sol.StatusName(st)
        assert st_name == expected_status_name, f"{name}: expected {expected_status_name}, got {st_name}"
        return {
            "control_id": name,
            "description": description,
            "mode_tested": mode,
            "n": n,
            "s_crit": s_crit,
            "r": n - s_crit,
            "family_size": len(fam),
            "poset_height": sa.poset_height(fam),
            "exact_rho_c": sa.exact_rho_c(fam, km),
            "min_d_xy": min_dxy,
            "avoid_sum": avoid_exact,
            "zf_vector": zf_val,
            "cpsat_status": st_name,
            "expected_status": expected_status_name,
            "bitmasks": fam,
        }

    u7, rm4 = 127, 15
    w_k3 = sa.union_closure([
        u7, u7 ^ 1, u7 ^ 2, u7 ^ 4, u7 ^ 3, u7 ^ 5, u7 ^ 6, rm4 << 3, (rm4 ^ 1) << 3, (rm4 ^ 2) << 3,
        *[kb | ((rm4 ^ (1 << u)) << 3) for kb in (1, 2, 4) for u in range(4)],
    ])
    w_star = sa.union_closure(
        [rm4 << 4]
        + [1 | ((rm4 ^ (1 << u)) << 4) for u in range(4)]
        + [q | ((rm4 ^ (1 << u)) << 4) for q in (2, 4, 8) for u in range(2)]
        + [p | ((rm4 ^ (1 << u)) << 4) for p in (3, 5, 9) for u in range(4)]
    )
    w_tri = sa.union_closure(
        [rm4 << 4]
        + [8 | ((rm4 ^ (1 << u)) << 4) for u in range(4)]
        + [q | ((rm4 ^ (1 << u)) << 4) for q in (1, 2, 4) for u in range(2)]
        + [e | ((rm4 ^ (1 << u)) << 4) for e in (3, 5, 6) for u in range(4)]
    )
    w_star_c2 = sa.union_closure(
        [rm4 << 4]
        + [2 | ((rm4 ^ (1 << u)) << 4) for u in range(4)]
        + [1 | ((rm4 ^ (1 << u)) << 4) for u in range(3)]
        + [4 | ((rm4 ^ (1 << u)) << 4) for u in range(3)]
        + [8 | (rm4 << 4)]
        + [p | ((rm4 ^ (1 << u)) << 4) for p in (3, 6, 10) for u in range(4)]
    )
    w_star_c2_relabeled = sorted(((m & ~3) | ((m >> 1) & 1) | ((m & 1) << 1)) for m in w_star_c2)
    fam_neg_r1 = sa.union_closure(
        [7, 15, 31, 63, rm4 << 3]
        + [((rm4 ^ (1 << u)) << 3) for u in range(4)]
        + [u7 ^ 1, u7 ^ 2, u7 ^ 4, u7 ^ 3, u7 ^ 5, u7 ^ 6]
    )

    controls = [
        _eval_witness("control_1_pos_k_eq_3", w_k3, 7, "K_eq_3", "OPTIMAL", 3, "Positive T6+d_xy witness for K_eq_3 (n=7, rho_c=3, H=5)"),
        _eval_witness("control_2_pos_k4_star", w_star, 8, "K4_Star", "OPTIMAL", 3, "Positive T6+d_xy witness for K4_Star with non-trivial z_1=5 (n=8, rho_c=3, H=5)"),
        _eval_witness("control_3_pos_k4_triangle", w_tri, 8, "K4_Triangle", "OPTIMAL", 3, "Positive T6+d_xy witness for K4_Triangle (n=8, rho_c=3, H=5)"),
        _eval_witness("control_4a_neg_wrong_orbit", w_star_c2, 8, "K4_Triangle", "INFEASIBLE", 3, "Matched orbit pair (a): Star centered at bit 2 rejected by K4_Triangle"),
        _eval_witness("control_4b_pos_relabeled_star", w_star_c2_relabeled, 8, "K4_Star", "OPTIMAL", 3, "Matched orbit pair (b): same family with bits 0<->1 swapped accepted by K4_Star"),
        _eval_witness("control_5_neg_t6_violating", fam_neg_r1, 7, "K_eq_3", "INFEASIBLE", 1, "T6-violating (rho_c=1, d_xy>=6, H=5) witness rejected by K_eq_3"),
    ]
    controls_doc = {"control_count": len(controls), "all_passed": True, "controls": controls}

    specs = (
        ("K_eq_3", range(5, 27)),
        ("K4_Star", range(5, 28)),
        ("K4_Triangle", range(5, 28)),
    )
    shard_rows: list[dict[str, Any]] = []
    idx = 0
    for mode, n_seq in specs:
        s_crit = 3 if mode == "K_eq_3" else 4
        for n in n_seq:
            idx += 1
            r = n - s_crit
            t_lo = 2 * n - 1
            t_hi = sa.exact_ft_t_ceiling(n, mode)
            m, _, _ = sa.build_minimal_fulltop_model(n, t_lo, t_hi, mode)
            sol = cp_model.CpSolver()
            sol.parameters.max_time_in_seconds = 30.0
            sol.parameters.num_search_workers = 1
            sol.parameters.linearization_level = 2
            cp_t0 = time.time()
            st_cp = sol.StatusName(sol.Solve(m))
            cp_dt = round(time.time() - cp_t0, 6)
            assert st_cp == "INFEASIBLE", f"CP-SAT ({mode}, n={n}) returned {st_cp}"

            z3_t0 = time.time()
            sa.verify_pillar4_z3_qf_lia_shard(n, mode)
            z3_dt = round(time.time() - z3_t0, 6)

            ub_h3 = 1 + r + (r * (r - 1)) // 2
            sig_cuts = len(sa.verified_upper_hull(list(range(1, ub_h3 + 1)), [sa.sigma_h3_ic_ub(r, z) for z in range(1, ub_h3 + 1)]))
            top_cuts = len(sa.verified_upper_hull(list(range(r + 1, ub_h3 + 1)), [sa.sigma_top_fiber_ub(r, z) for z in range(r + 1, ub_h3 + 1)]))

            shard_rows.append(
                {
                    "shard_index": idx,
                    "mode": mode,
                    "n": n,
                    "r": r,
                    "t_lo": t_lo,
                    "t_hi": t_hi,
                    "cpsat_status": st_cp,
                    "cpsat_wall_sec": cp_dt,
                    "cpsat_num_branches": int(sol.NumBranches()),
                    "cpsat_num_conflicts": int(sol.NumConflicts()),
                    "z3_qf_lia_status": "unsat",
                    "z3_wall_sec": z3_dt,
                    "z3_sig_hull_cuts": sig_cuts,
                    "z3_top_hull_cuts": top_cuts,
                }
            )
    assert len(shard_rows) == 68
    shards_doc = {
        "total_shards": len(shard_rows),
        "cpsat_workers": 1,
        "cpsat_linearization_level": 2,
        "cpsat_infeasible_count": sum(1 for row in shard_rows if row["cpsat_status"] == "INFEASIBLE"),
        "z3_unsat_count": sum(1 for row in shard_rows if row["z3_qf_lia_status"] == "unsat"),
        "total_cpsat_sec": round(sum(row["cpsat_wall_sec"] for row in shard_rows), 4),
        "total_z3_sec": round(sum(row["z3_wall_sec"] for row in shard_rows), 4),
        "total_wall_sec": round(time.time() - t_all0, 4),
        "shards": shard_rows,
    }
    p4_verify = sa.verify_pillar4_finite_closure(workers=1, z3_crosscheck=True)
    return controls_doc, shards_doc, shard_rows, p4_verify


def main() -> None:
    t0 = time.time()
    CERT_DIR.mkdir(parents=True, exist_ok=True)

    farkas_doc, p1_res, p2_res = _export_farkas_and_run_p1_p2()
    _write_json(CERT_DIR / "farkas_certificates.json", farkas_doc)

    p3_doc, p3_res = _export_pillar3()
    _write_json(CERT_DIR / "pillar3_analytic_table.json", p3_doc)

    controls_doc, shards_doc, shard_rows, p4_verify = _export_pillar4()
    _write_json(CERT_DIR / "pillar4_soundness_controls.json", controls_doc)
    _write_json(CERT_DIR / "pillar4_68_shards_dual_solver.json", shards_doc)

    csv_path = CERT_DIR / "pillar4_68_shards_summary.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(shard_rows[0].keys()), lineterminator="\n")
        writer.writeheader()
        writer.writerows(shard_rows)

    farkas_trees_path = CERT_DIR / "pillar4_68_shards_farkas_trees.json"
    farkas_trees_doc = json.loads(farkas_trees_path.read_text(encoding="utf-8"))
    assert farkas_trees_doc["shard_count"] == 68
    assert farkas_trees_doc["total_farkas_leaves"] == 414
    farkas_trees_sha = hashlib.sha256(farkas_trees_path.read_bytes()).hexdigest()

    audit_sha = hashlib.sha256((AUDIT_DIR / "standalone_height5_audit.py").read_bytes()).hexdigest()
    manifest = {
        "project": "Frankl's Union-Closed Sets Conjecture for Families of Height at Most Five",
        "author": "Jen-Hao Ou",
        "orcid": "0009-0006-2540-8936",
        "correspondence_email": "overmanou@ntu.edu.tw",
        "zenodo_doi": "10.5281/zenodo.25139966",
        "python_version": sys.version.split()[0],
        "platform": platform.platform(),
        "sympy_version": sp.__version__,
        "z3_version": z3.get_version_string(),
        "ortools_version": cp_model.__name__,
        "standalone_audit_sha256": audit_sha,
        "pillar4_farkas_trees_sha256": farkas_trees_sha,
        "lean_formalization": {
            "toolchain": "leanprover/lean4:v4.36.0",
            "module_count": 21,
            "external_dependencies": 0,
            "sorry_count": 0,
            "custom_axiom_count": 0,
            "native_decide_count": 0,
            "unconditional_theorems": [
                "tian_union_closed_height4",
                "frankl_union_closed_height5",
                "frankl_union_closed_height6_with_bottom",
            ],
            "pillar4_farkas_tree_shards": int(farkas_trees_doc["shard_count"]),
            "pillar4_farkas_tree_leaves": int(farkas_trees_doc["total_farkas_leaves"]),
        },
        "determinism_settings": {
            "cpsat_num_search_workers": 1,
            "cpsat_linearization_level": 2,
            "pillar1_z3_logic": "QF_NIA",
            "pillar2_z3_logic": "QF_LIA",
            "pillar4_z3_logic": "QF_LIA",
        },
        "summary_results": {
            "pillar1": p1_res,
            "pillar2": p2_res,
            "pillar3": p3_res,
            "pillar4": p4_verify,
            "total_export_elapsed_sec": round(time.time() - t0, 4),
        },
    }
    try:
        import ortools  # type: ignore
        manifest["ortools_version"] = ortools.__version__
    except Exception:
        pass
    _write_json(CERT_DIR / "environment_manifest.json", manifest)

    print(
        f"CERTIFICATES GENERATED in {round(time.time() - t0, 4)}s: "
        f"farkas={farkas_doc['certificate_count']}, controls={controls_doc['control_count']}/6, "
        f"shards={shards_doc['cpsat_infeasible_count']}/68 CP-SAT + {shards_doc['z3_unsat_count']}/68 Z3"
    )


if __name__ == "__main__":
    main()
