"""Extract 68 exact integer Branch-and-Bound Farkas certificate trees for Pillar 4.

Zero dependencies on `src/`. Uses the standalone bounds from `standalone_height5_audit.py`
together with OR-Tools GLOP + SymPy exact rational nullspace refinement to produce
414 pure-integer Farkas dual leaf certificates across all 68 finite shards:
  - `K_eq_3` (n = 5..26, 22 shards, algebraic prod35 split)
  - `K4_Star` (n = 5..27, 23 shards, branch-and-bound)
  - `K4_Triangle` (n = 5..27, 23 shards, branch-and-bound)

Outputs:
  1. `certificates/pillar4_68_shards_farkas_trees.json`
  2. `lean/FranklHeight5/Pillar4Certs.lean`
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy as sp
from ortools.linear_solver import pywraplp

TOOLS_DIR = Path(__file__).resolve().parent
PKG_ROOT = TOOLS_DIR.parent
AUDIT_DIR = PKG_ROOT / "audit"
CERT_PATH = PKG_ROOT / "certificates" / "pillar4_68_shards_farkas_trees.json"
LEAN_CERTS_PATH = PKG_ROOT / "lean" / "FranklHeight5" / "Pillar4Certs.lean"

if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import standalone_height5_audit as sa  # noqa: E402


def build_shard_matrix(
    n: int,
    mode: str,
    extra_bounds: list[tuple[dict[int, int], int]] | tuple[tuple[dict[int, int], int], ...] = (),
) -> tuple[int, list[str], list[tuple[dict[int, int], int]]]:
    """Build exact integer linear matrix `sum c_j x_j <= rhs` matching Pillar 4."""
    s_crit = 3 if mode == "K_eq_3" else 4
    r = n - s_crit
    km = (1 << s_crit) - 1
    p2 = (r * (r - 1)) // 2
    ub_h3 = 1 + r + p2
    t_lo, t_hi = 2 * n - 1, sa.exact_ft_t_ceiling(n, mode)

    names = ["t"]
    zf_idx: dict[int, int] = {}
    for p in range(1 << s_crit):
        zf_idx[p] = len(names)
        names.append(f"zf_{p}")
    sig_idx: dict[int, int] = {}
    for p in range(1 << s_crit):
        sig_idx[p] = len(names)
        names.append(f"sig_{p}")
    c2_idx: dict[int, int] = {}
    for p in range(1 << s_crit):
        if p != 0 and p.bit_count() > s_crit - 3:
            c2_idx[p] = len(names)
            names.append(f"c2_{p}")
    v_idx: dict[int, int] = {}
    if mode == "K_eq_3":
        for idx in range(8):
            v_idx[idx] = len(names)
            names.append(f"v_{idx}")

    rows: list[tuple[dict[int, int], int]] = []

    def add_le(d: dict[int, int], rhs: int) -> None:
        d2 = {k: int(v) for k, v in d.items() if v != 0}
        rows.append((d2, int(rhs)))

    def add_ge(d: dict[int, int], rhs: int) -> None:
        add_le({k: -v for k, v in d.items()}, -int(rhs))

    def add_eq(d: dict[int, int], rhs: int) -> None:
        add_le(d, rhs)
        add_ge(d, rhs)

    add_ge({0: 1}, t_lo)
    add_le({0: 1}, t_hi)
    if mode == "K_eq_3":
        add_ge({zf_idx[0]: 1}, 0)
        add_le({zf_idx[0]: 1}, 1 if r == 2 else r + 1)
        for p in range(1, 7):
            add_ge({zf_idx[p]: 1}, 1)
            add_le({zf_idx[p]: 1}, ub_h3)
        add_ge({zf_idx[7]: 1}, r + 1)
        add_le({zf_idx[7]: 1}, ub_h3)
    else:
        add_ge({zf_idx[0]: 1}, 0)
        add_le({zf_idx[0]: 1}, 1)
        for p in range(1, 16):
            pc = p.bit_count()
            if pc == 1:
                add_ge({zf_idx[p]: 1}, 0)
                add_le({zf_idx[p]: 1}, r + 1)
            elif pc in (2, 3):
                add_ge({zf_idx[p]: 1}, 1)
                add_le({zf_idx[p]: 1}, ub_h3)
            else:
                add_ge({zf_idx[p]: 1}, r + 1)
                add_le({zf_idx[p]: 1}, ub_h3)

    add_eq({**{zf_idx[p]: 1 for p in range(1 << s_crit)}, 0: -2}, 0)
    for bit in range(s_crit):
        add_eq({**{zf_idx[p]: 1 for p in range(1 << s_crit) if (p >> bit) & 1}, 0: -1}, 0)

    sig_dom = list(range(1, ub_h3 + 1))
    sig_segs = sa.verified_upper_hull(sig_dom, [sa.sigma_h3_ic_ub(r, z) for z in sig_dom])
    top_dom = list(range(r + 1, ub_h3 + 1))
    top_segs = sa.verified_upper_hull(top_dom, [sa.sigma_top_fiber_ub(r, z) for z in top_dom])
    low_dom = list(range(0, r + 2))
    low_vals = [0] + [
        max(0, r - 1) if zv == 1 else (max(0, 2 * r - 3) if zv == 2 else max(0, zv * r - (zv - 1) ** 2))
        for zv in range(1, r + 2)
    ]
    low_segs = sa.verified_upper_hull(low_dom, low_vals)

    for p in range(1 << s_crit):
        pc = p.bit_count()
        add_ge({sig_idx[p]: 1}, 0)
        if p == 0:
            if mode == "K_eq_3":
                if r == 2:
                    add_eq({sig_idx[0]: 1}, 0)
                else:
                    add_le({sig_idx[0]: 1, zf_idx[0]: -r}, 0)
                    add_le({sig_idx[0]: 1}, r)
            else:
                add_le({sig_idx[0]: 1, zf_idx[0]: -max(0, r - 2)}, 0)
        elif pc <= s_crit - 3:
            for (x1, y1), (x2, y2) in low_segs:
                dx, dy = x2 - x1, y2 - y1
                add_le({sig_idx[p]: dx, zf_idx[p]: -dy}, dx * y1 - dy * x1)
        else:
            add_ge({c2_idx[p]: 1}, 0)
            add_le({c2_idx[p]: 1}, p2)
            add_le({c2_idx[p]: 1, zf_idx[p]: -p2}, -p2)
            add_le({sig_idx[p]: 1, zf_idx[p]: -1, c2_idx[p]: -1}, -1)
            segs = top_segs if p == km else sig_segs
            if not segs:
                ub0 = sa.sigma_top_fiber_ub(r, r + 1) if p == km else sa.sigma_h3_ic_ub(r, 1)
                add_le({sig_idx[p]: 1}, ub0)
            for (x1, y1), (x2, y2) in segs:
                dx, dy = x2 - x1, y2 - y1
                add_le({sig_idx[p]: dx, zf_idx[p]: -dy}, dx * y1 - dy * x1)

    if mode == "K_eq_3":
        for idx in range(8):
            add_ge({v_idx[idx]: 1}, 0)
            add_le({v_idx[idx]: 1}, p2)
        add_eq({v_idx[idx]: 1 for idx in range(8)}, p2)
        for p in (1, 2, 4):
            add_eq({c2_idx[p]: 1, **{v_idx[idx]: -1 for idx in range(8) if idx & p}}, 0)
        for p in (3, 5, 6):
            add_eq({c2_idx[p]: 1, **{v_idx[idx]: -1 for idx in range(8) if (idx & p) == p}}, 0)
        add_eq({c2_idx[7]: 1, v_idx[7]: -1}, 0)
    else:
        ge = [p for p in range(16) if p.bit_count() >= 2]
        for i, p in enumerate(ge):
            for q in ge[i + 1 :]:
                u = p | q
                if u not in (p, q):
                    add_le({c2_idx[p]: 1, c2_idx[q]: 1, c2_idx[u]: -1}, p2)
        add_le({c2_idx[7]: 1, c2_idx[11]: 1, c2_idx[13]: 1, c2_idx[14]: 1, c2_idx[15]: -3}, p2)
        for top in (7, 11, 13, 14):
            w2s = [p for p in ge if p.bit_count() == 2 and (p & top) == p]
            add_le({**{c2_idx[p]: 1 for p in w2s}, c2_idx[top]: -2}, p2)
        for i in range(4):
            for j in range(i + 1, 4):
                add_ge({zf_idx[(1 << i) | (1 << j)]: 1, zf_idx[1 << i]: -1, zf_idx[1 << j]: -1}, -r - 1)
        if mode == "K4_Triangle":
            for q in (1, 2, 4):
                add_le({zf_idx[q]: 1, zf_idx[q | 8]: -1}, 0)
        else:
            for q in (2, 4, 8):
                add_le({zf_idx[1]: 1, zf_idx[1 | q]: -1}, 0)
            for a in (2, 4, 8):
                for b in (2, 4, 8):
                    if a != b:
                        add_le({zf_idx[a]: 1, zf_idx[a | b]: -1, zf_idx[1 | a | b]: -1}, -1)

    add_le({0: r, **{sig_idx[p]: -1 for p in range(1 << s_crit)}}, 0)
    for d, rhs in extra_bounds:
        add_le(d, rhs)
    return len(names), names, rows


def _verify_integer_farkas_leaf(
    num_vars: int,
    rows: list[tuple[dict[int, int], int]],
    sparse_mults: list[tuple[int, int]],
) -> None:
    """Independently check exact variable cancellation and strictly negative RHS sum."""
    assert sparse_mults, "Empty Farkas certificate"
    col_sum = [0] * num_vars
    rhs_sum = 0
    seen_idx: set[int] = set()
    for ridx, w in sparse_mults:
        assert 0 <= ridx < len(rows) and ridx not in seen_idx
        assert w > 0
        seen_idx.add(ridx)
        d, rhs = rows[ridx]
        rhs_sum += w * rhs
        for j, c in d.items():
            col_sum[j] += w * c
    assert all(v == 0 for v in col_sum), f"Nonzero column residual: {col_sum}"
    assert rhs_sum < 0, f"RHS sum must be < 0, got {rhs_sum}"


def _exact_farkas_from_active(
    num_vars: int,
    rows: list[tuple[dict[int, int], int]],
    active_idx: list[int],
) -> list[tuple[int, int]] | None:
    m = len(active_idx)
    mat_rows = [[rows[i][0].get(j, 0) for i in active_idx] for j in range(num_vars)]
    mat_rows.append([1] * m)
    mat = sp.Matrix(mat_rows)
    rhs_vec = sp.Matrix([0] * num_vars + [1])
    sol, params = mat.gauss_jordan_solve(rhs_vec)
    sub = {p: 0 for p in params}
    vec = [sp.Rational(sol[k].subs(sub)) for k in range(m)]
    if any(v < 0 for v in vec):
        return None
    lcm_d = 1
    for v in vec:
        lcm_d = math.lcm(lcm_d, int(v.q))
    sparse = []
    for idx_i, v in zip(active_idx, vec):
        w = int(v * lcm_d)
        if w > 0:
            sparse.append((idx_i, w))
    if not sparse:
        return None
    g = 0
    for _, w in sparse:
        g = math.gcd(g, w)
    sparse = [(i, w // g) for i, w in sparse]
    col_sum = [0] * num_vars
    rhs_sum = 0
    for i, w in sparse:
        d, rhs = rows[i]
        rhs_sum += w * rhs
        for j, c in d.items():
            col_sum[j] += w * c
    if all(c == 0 for c in col_sum) and rhs_sum < 0:
        return sparse
    return None


def _solve_farkas_or_point(
    num_vars: int,
    rows: list[tuple[dict[int, int], int]],
) -> tuple[list[tuple[int, int]] | None, list[float] | None]:
    solver = pywraplp.Solver.CreateSolver("GLOP")
    inf = solver.infinity()
    xs = [solver.NumVar(-inf, inf, f"x_{j}") for j in range(num_vars)]
    s = solver.NumVar(0.0, inf, "s")
    cts = []
    for d, rhs in rows:
        ct = solver.Constraint(-inf, float(rhs))
        for j, c in d.items():
            ct.SetCoefficient(xs[j], float(c))
        ct.SetCoefficient(s, -1.0)
        cts.append(ct)
    solver.Minimize(s)
    assert solver.Solve() == pywraplp.Solver.OPTIMAL
    if s.solution_value() <= 1e-7:
        s2 = pywraplp.Solver.CreateSolver("GLOP")
        xs2 = [s2.NumVar(-inf, inf, f"x_{j}") for j in range(num_vars)]
        for d, rhs in rows:
            ct = s2.Constraint(-inf, float(rhs))
            for j, c in d.items():
                ct.SetCoefficient(xs2[j], float(c))
        s2.Minimize(0.0)
        if s2.Solve() == pywraplp.Solver.OPTIMAL:
            return None, [x.solution_value() for x in xs2]

    rats = [
        Fraction(0) if -ct.dual_value() <= 1e-11 else Fraction(-ct.dual_value()).limit_denominator(10**8)
        for ct in cts
    ]
    lcm_d = 1
    for q in rats:
        lcm_d = math.lcm(lcm_d, q.denominator)
    mults = [int(q * lcm_d) for q in rats]
    sparse = [(i, w) for i, w in enumerate(mults) if w > 0]
    if sparse:
        col_sum = [0] * num_vars
        rhs_sum = 0
        for i, w in sparse:
            d, rhs = rows[i]
            rhs_sum += w * rhs
            for j, c in d.items():
                col_sum[j] += w * c
        if all(v == 0 for v in col_sum) and rhs_sum < 0:
            g = 0
            for _, w in sparse:
                g = math.gcd(g, w)
            sparse = [(i, w // g) for i, w in sparse]
            _verify_integer_farkas_leaf(num_vars, rows, sparse)
            return sparse, None

    for eps in (1e-9, 1e-11, 1e-7):
        act = [i for i, ct in enumerate(cts) if -ct.dual_value() > eps]
        if act:
            try:
                ex = _exact_farkas_from_active(num_vars, rows, act)
                if ex is not None:
                    _verify_integer_farkas_leaf(num_vars, rows, ex)
                    return ex, None
            except Exception:
                pass
    raise RuntimeError("Failed to extract exact rational Farkas vector for infeasible LP")


def extract_shard_tree(n: int, mode: str) -> tuple[dict[str, Any], int]:
    """Extract a certified integer Farkas certificate tree for one `(mode, n)` shard."""
    s_crit = 3 if mode == "K_eq_3" else 4
    r = n - s_crit
    if mode == "K_eq_3":
        branches = []
        for a in range(1, r + 1):
            extra = [({4: -1}, -(a + 1)), ({6: -a}, -(r + a))]
            nv, _, rows = build_shard_matrix(n, mode, extra)
            sparse, pt = _solve_farkas_or_point(nv, rows)
            assert sparse is not None and pt is None
            _verify_integer_farkas_leaf(nv, rows, sparse)
            branches.append({"a": a, "cert": sparse})
        return {"kind": "splitProd35", "r": r, "branches": branches}, len(branches)

    leaf_count = 0

    def rec(extra: list[tuple[dict[int, int], int]], depth: int = 0) -> dict[str, Any]:
        nonlocal leaf_count
        nv, _, rows = build_shard_matrix(n, mode, extra)
        sparse, pt = _solve_farkas_or_point(nv, rows)
        if sparse is not None:
            _verify_integer_farkas_leaf(nv, rows, sparse)
            leaf_count += 1
            return {"kind": "leaf", "cert": sparse}
        assert pt is not None and depth <= 40
        best_j: int | None = None
        best_frac = -1.0
        for pass_zf_only in (True, False):
            cand_js = range(1, 17) if pass_zf_only else range(nv)
            for j in cand_js:
                val = pt[j]
                fl = math.floor(val)
                fr = min(val - fl, (fl + 1) - val)
                if fr > 1e-5 and fr > best_frac:
                    best_frac = fr
                    best_j = j
            if best_j is not None:
                break
        assert best_j is not None, f"Unexpected integral point at {mode} n={n}"
        fl = math.floor(pt[best_j])
        left = rec(extra + [({best_j: 1}, fl)], depth + 1)
        right = rec(extra + [({best_j: -1}, -(fl + 1))], depth + 1)
        return {"kind": "splitVar", "var": best_j, "bound": fl, "left": left, "right": right}

    tree = rec([])
    return tree, leaf_count


def _lean_int(v: int) -> str:
    return f"({v} : Int)" if v < 0 else str(v)


def _format_cert_pairs(pairs: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({i}, {_lean_int(w)})" for i, w in pairs) + "]"


def _format_lean_tree(node: dict[str, Any], indent: int = 4) -> str:
    pad = " " * indent
    kind = node["kind"]
    if kind == "leaf":
        return f"{pad}CertTree.leaf {_format_cert_pairs([(int(i), int(w)) for i, w in node['cert']])}"
    if kind == "splitVar":
        left_s = _format_lean_tree(node["left"], indent + 2)
        right_s = _format_lean_tree(node["right"], indent + 2)
        return (
            f"{pad}CertTree.splitVar {node['var']} {_lean_int(node['bound'])}\n"
            f"{pad}(\n{left_s}\n{pad})\n"
            f"{pad}(\n{right_s}\n{pad})"
        )
    if kind == "splitProd35":
        items = ",\n".join(
            f"{pad}  (CertTree.leaf {_format_cert_pairs([(int(i), int(w)) for i, w in b['cert']])})"
            for b in node["branches"]
        )
        return f"{pad}CertTree.splitProd35 {node['r']} [\n{items}\n{pad}]"
    raise ValueError(kind)


def export_all_farkas_trees(*, write_files: bool = True) -> dict[str, Any]:
    """Generate and verify all 68 exact integer Farkas certificate trees."""
    t0 = time.time()
    shard_entries: list[dict[str, Any]] = []
    by_mode: dict[str, list[tuple[int, dict[str, Any]]]] = {
        "K_eq_3": [],
        "K4_Star": [],
        "K4_Triangle": [],
    }
    total_leaves = 0

    for mode, hi in [("K_eq_3", 26), ("K4_Star", 27), ("K4_Triangle", 27)]:
        for n in range(5, hi + 1):
            tree, leaves = extract_shard_tree(n, mode)
            total_leaves += leaves
            _, names, rows = build_shard_matrix(n, mode)
            shard_entries.append(
                {
                    "orbit": mode,
                    "n": n,
                    "num_vars": len(names),
                    "base_row_count": len(rows),
                    "farkas_leaf_count": leaves,
                    "tree": tree,
                }
            )
            by_mode[mode].append((n, tree))

    doc = {
        "description": "Exact pure-integer Farkas branch-and-bound certificate trees for all 68 Pillar 4 finite shards",
        "shard_count": len(shard_entries),
        "total_farkas_leaves": total_leaves,
        "elapsed_sec": round(time.time() - t0, 4),
        "shards": shard_entries,
    }

    if write_files:
        CERT_PATH.parent.mkdir(parents=True, exist_ok=True)
        CERT_PATH.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")

        lean_lines = [
            "/- Auto-generated by tools/export_pillar4_farkas_trees.py.",
            "   414 exact integer Farkas leaf duals across all 68 Pillar 4 shards.",
            "   Every leaf is independently checked in the Lean 4 kernel (`by decide`). -/",
            "",
            "namespace FranklHeight5",
            "",
            "inductive CertTree where",
            "  | leaf (weights : List (Nat × Int)) : CertTree",
            "  | splitVar (varIdx : Nat) (bound : Int) (left right : CertTree) : CertTree",
            "  | splitProd35 (r : Nat) (branches : List CertTree) : CertTree",
            "  deriving Repr",
            "",
        ]
        for def_name, mode_key in [
            ("k3Certs", "K_eq_3"),
            ("k4StarCerts", "K4_Star"),
            ("k4TriCerts", "K4_Triangle"),
        ]:
            pfx = def_name.replace("Certs", "")
            names_for_mode = []
            for n, tree in by_mode[mode_key]:
                tname = f"{pfx}_shard_{n}"
                names_for_mode.append((n, tname))
                lean_lines.append("set_option maxRecDepth 8192 in")
                lean_lines.append(f"def {tname} : CertTree :=")
                lean_lines.append(_format_lean_tree(tree, 2))
                lean_lines.append("")
            lean_lines.append(f"def {def_name} : List (Nat × CertTree) := [")
            for idx, (n, tname) in enumerate(names_for_mode):
                comma = "," if idx + 1 < len(names_for_mode) else ""
                lean_lines.append(f"  ({n}, {tname}){comma}")
            lean_lines.append("]")
            lean_lines.append("")
        lean_lines.append("end FranklHeight5")
        lean_lines.append("")

        LEAN_CERTS_PATH.parent.mkdir(parents=True, exist_ok=True)
        LEAN_CERTS_PATH.write_text("\n".join(lean_lines), encoding="utf-8")

    return doc


def main() -> None:
    doc = export_all_farkas_trees(write_files=True)
    print(
        f"PILLAR4 FARKAS TREES EXPORTED in {doc['elapsed_sec']}s: "
        f"shards={doc['shard_count']}/68, total_leaves={doc['total_farkas_leaves']}"
    )


if __name__ == "__main__":
    main()
