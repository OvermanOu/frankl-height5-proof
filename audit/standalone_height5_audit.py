"""Zero-src-import standalone dual-solver & Farkas audit for Frankl's Conjecture at Poset Height 5.

Establishes across ALL universe sizes n in N and ALL family sizes |F| in N (empty-set-free
convention, Chenxiao Tian arXiv:2608.25147, zero continuous weight relaxations; mathematically
self-contained alongside docs/adversarial_review_dossier.md):
  - Pillar 1: ALL nonfull critical pairs eliminated for ALL n >= 5, ALL t in N
              (N21c combinatoric + N32a, N33a, N34a-b via Z3 QF_NIA AND 11 structurally bound
               SymPy Farkas certificates transcribed from the exact same single-source equations).
  - Pillar 2: ALL |K| >= 5 All-Pairs Full-Top eliminated for ALL n >= 5, ALL t in N
              (Complete bound-multiplier SymPy Farkas closure of BOTH Lemma 2.1 [7 exhaustive
               cases] and Lemma 2.2 [3 exhaustive cases] — zero Z3 black-box dependency —
               independently cross-checked by Z3 QF_LIA and closed via N35(b) SymPy).
  - Pillar 3: ALL K_eq_3 (n >= 27) and ALL |K| = 4 Full-Top (n >= 28) eliminated for ALL r >= 24,
              ALL t in N (N35a with r in {4,5} exact CP-SAT, N35b-c SymPy + exact d_xy>=n-1
              rho_c in {1, 2} negative controls).
  - Pillar 4: ALL 68 finite residual shards (K_eq_3 n=5..26, K4_Star n=5..27, K4_Triangle n=5..27, ALL t)
              proven INFEASIBLE deterministically via single-thread CP-SAT (workers=1, linearization=2)
              AND independently cross-checked 68/68 UNSAT via pure Z3 QF_LIA with exact prod35
              linearization, plus 6 model-invoking T6+d_xy soundness controls (matched Star/Triangle pair).

Dependencies: ONLY Python stdlib + sympy + z3 + ortools (ZERO imports from src/).
"""

from __future__ import annotations

import argparse
import itertools
import math
import time
from typing import Any

import sympy as sp
import z3
from ortools.sat.python import cp_model


# =============================================================================
# Tiny Self-Contained Combinatorial Helpers (Zero src/ Imports)
# =============================================================================


def union_closure(seeds: list[int]) -> list[int]:
    """Return sorted nonempty union-closure of a bitmask family."""
    cur = {m for m in seeds if m != 0}
    while True:
        nxt = set(cur)
        lst = sorted(cur)
        for i, a in enumerate(lst):
            for b in lst[i + 1 :]:
                nxt.add(a | b)
        if len(nxt) == len(cur):
            return sorted(cur)
        cur = nxt


def poset_height(masks: list[int]) -> int:
    """Exact vertex-count poset height H(F) = max chain length in (masks, subseteq)."""
    ordered = sorted(set(masks), key=lambda m: (m.bit_count(), m))
    dp: dict[int, int] = {}
    best = 0
    for m in ordered:
        h = 1
        for prev, pv in dp.items():
            if prev != m and (prev & m) == prev and pv + 1 > h:
                h = pv + 1
        dp[m] = h
        if h > best:
            best = h
    return best


def is_separating(masks: list[int], n: int) -> bool:
    """Return True iff every distinct pair (i, j) has F_i != F_j."""
    sigs = [frozenset(m for m in masks if (m >> u) & 1) for u in range(n)]
    return len(set(sigs)) == n


def join_irreducibles_masks(masks: list[int]) -> list[int]:
    """Return all join-irreducible elements J(F) under set union."""
    s = sorted(set(masks))
    out: list[int] = []
    for m in s:
        sub = 0
        for prev in s:
            if prev != m and (prev & m) == prev:
                sub |= prev
        if sub != m:
            out.append(m)
    return out


def exact_rho_c(masks: list[int], k_mask: int) -> int:
    """Compute minimal critical join-cover number rho_c on bitmask `k_mask`."""
    jis = join_irreducibles_masks(masks)
    k_traces = sorted({j & k_mask for j in jis if (j & k_mask) != 0})
    for size in range(1, len(k_traces) + 1):
        for comb in itertools.combinations(k_traces, size):
            acc = 0
            for c in comb:
                acc |= c
            if acc == k_mask:
                return size
    return 1 << 20


def cov2_count(bars: list[int], r: int) -> int:
    """Count distinct pairs {u, v} subset [r] covered by at least one set in `bars`."""
    pairs: set[tuple[int, int]] = set()
    for d in bars:
        bits = [u for u in range(r) if (d >> u) & 1]
        for idx, u in enumerate(bits):
            for v in bits[idx + 1 :]:
                pairs.add((u, v))
    return len(pairs)


def sigma_h3_ic_ub(r: int, z: int) -> int:
    """Theorem N35(a): universal upper bound on Sigma(A) for 0 in A subseteq 2^[r], IC, H(A) <= 3, |A| = z."""
    if z <= 1 or r <= 0:
        return 0
    if z == 2:
        return r
    best = 0
    for a in range(1, min(r, z - 1) + 1):
        b = z - 1 - a
        if a == 1:
            if b <= r - 1:
                best = max(best, r + b * (r - b))
        else:
            for d1 in range(0, min(b, r - 1) + 1):
                s1_max = r - max(d1, a - 1)
                if s1_max < 1:
                    continue
                d2 = min(d1, b + 1 - d1)
                val = r + d1 * s1_max + d2 * (r - s1_max)
                if val > best:
                    best = val
    return best


def sigma_top_fiber_ub(r: int, z: int) -> int:
    """Theorem N35(b): upper bound on Sigma(bar_F_K) requiring T0, T3(ii)-(iii), AND rho_c(F) >= 3 (T6 prop:rho-bounds)."""
    if z <= r or r <= 0:
        return 0
    best = 0
    for a in range(1, r + 1):
        b = z - 1 - a
        if b < r - a:
            continue
        if b == 0:
            best = max(best, r)
            continue
        disc = b * b + 4 * a * (a - 1) * b
        sum_k = min(a * b, (b + math.isqrt(disc)) // 2)
        cand = r + sum_k
        if cand > best:
            best = cand
    return best


def verified_upper_hull(dom: list[int], vals: list[int]) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    """Compute exact integer upper-convex-hull segments and assert every secant dominates `vals`."""
    pts = list(zip(dom, vals))
    if len(pts) <= 1:
        return []
    hull: list[tuple[int, int]] = []
    for p in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (x2 - x1) * (p[1] - y1) - (y2 - y1) * (p[0] - x1) >= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    segs = list(zip(hull[:-1], hull[1:]))
    for (x1, y1), (x2, y2) in segs:
        dx, dy = x2 - x1, y2 - y1
        assert dx > 0 and all(dx * y <= dx * y1 + dy * (x - x1) for x, y in pts)
    return segs


def exact_ft_t_ceiling(n: int, mode: str) -> int:
    """Analytical upper bound on t for Full-Top mode at universe size n (derived via T6 H<=3)."""
    s_crit = 3 if mode == "K_eq_3" else 4
    r = n - s_crit
    ub_h3 = 1 + r + (r * (r - 1)) // 2
    if mode == "K_eq_3":
        return ((r + 1) + 7 * ub_h3) // 2
    return (1 + 4 * (r + 1) + 11 * ub_h3) // 2


def _sympy_to_z3(expr: sp.Expr | int, env: dict[sp.Symbol, z3.ArithRef]) -> z3.ArithRef:
    """Mechanically transcribe a SymPy integer polynomial expression into Z3 (single source of truth)."""
    e = sp.sympify(expr)
    if e.is_Integer:
        return z3.IntVal(int(e))
    if e.is_Symbol:
        return env[e]
    if e.is_Add:
        acc = _sympy_to_z3(e.args[0], env)
        for arg in e.args[1:]:
            acc = acc + _sympy_to_z3(arg, env)
        return acc
    if e.is_Mul:
        acc = _sympy_to_z3(e.args[0], env)
        for arg in e.args[1:]:
            acc = acc * _sympy_to_z3(arg, env)
        return acc
    if e.is_Pow:
        base, exp = e.args
        assert exp.is_Integer and int(exp) >= 0
        k = int(exp)
        if k == 0:
            return z3.IntVal(1)
        b_z3 = _sympy_to_z3(base, env)
        acc = b_z3
        for _ in range(k - 1):
            acc = acc * b_z3
        return acc
    raise TypeError(f"Unsupported SymPy expression for Z3 transcription: {e!r}")


def _assert_farkas_certificate(
    terms: list[tuple[sp.Expr | int, sp.Expr, str]],
    nonneg_vars: list[sp.Symbol],
    shifts: list[tuple[sp.Symbol, int]],
) -> int:
    """Verify a structurally bound Farkas certificate from explicit `(multiplier, expr, kind)` triples.

    Each triple is `(lam, expr, kind)` where `kind == "eq"` means `expr == 0` and `kind == "ge"` means
    `expr >= 0`. Internally enforces:
      1) Every `kind` is strictly `"eq"` or `"ge"`;
      2) For EVERY `"ge"` term, `lam` is nonnegative on the shifted domain (zero unallowed symbols,
         all shifted monomial coefficients >= 0);
      3) Assembles `comb_ge0 = sum(lam * expr)` internally (impossible to decouple multipliers from terms);
      4) `-comb_ge0` on the shifted domain has ZERO uneliminated variables beyond `nonneg_vars` and
         shifted parameters;
      5) At the shifted origin, constant term is STRICTLY > 0 (returned for exact auditing);
      6) Every shifted monomial coefficient of `-comb_ge0` is >= 0.
    """
    d_map = {sym: sp.Symbol(f"d_{sym.name}") for sym, _ in shifts}
    shift_map = {sym: base + d_map[sym] for sym, base in shifts}
    d_syms = [d_map[sym] for sym, _ in shifts]
    u_syms = list(nonneg_vars) + d_syms

    comb_ge0: sp.Expr = sp.Integer(0)
    for lam, expr, kind in terms:
        assert kind in ("eq", "ge"), f"Invalid constraint kind: {kind!r}"
        lam_s = sp.sympify(lam)
        if kind == "ge":
            lam_sub = sp.expand(lam_s.subs(shift_map))
            assert lam_sub.free_symbols <= set(u_syms), f"Unallowed multiplier symbols: {lam_sub.free_symbols - set(u_syms)}"
            if lam_sub.free_symbols:
                lam_poly = sp.Poly(lam_sub, *u_syms)
                assert all(sp.Rational(c) >= 0 for c in lam_poly.coeffs()), f"Negative shifted multiplier coeff in {lam_s}"
            else:
                assert sp.Rational(lam_sub) >= 0, f"Negative constant multiplier {lam_s}"
        comb_ge0 += lam_s * sp.sympify(expr)

    neg_expr = sp.expand((-comb_ge0).subs(shift_map))
    assert neg_expr.free_symbols <= set(u_syms), f"Uneliminated symbols: {neg_expr.free_symbols - set(u_syms)}"
    if not u_syms:
        val = sp.Rational(neg_expr)
        assert val > 0, f"Origin constant must be > 0, got {val}"
        return int(val)
    poly = sp.Poly(neg_expr, *u_syms)
    const_term = sp.Rational(poly.nth(*(0 for _ in u_syms)))
    assert const_term > 0, f"Origin constant must be > 0, got {const_term}"
    assert all(sp.Rational(c) >= 0 for c in poly.coeffs()), "Negative shifted monomial coefficient in certificate"
    return int(const_term)


# =============================================================================
# Pillar 1: Complete Nonfull Critical-Pair Extinction (ALL n >= 5, ALL t in N)
# =============================================================================


def verify_pillar1_nonfull_extinction() -> dict[str, Any]:
    """Verify Lemmas 1.2-1.4 (N32a, N33a, N34a-b) via single-source SymPy Farkas AND Z3 QF_NIA."""
    t0 = time.time()

    def _mk_z3_env(syms: list[sp.Symbol]) -> dict[sp.Symbol, z3.ArithRef]:
        return {s: z3.Int(s.name) for s in syms}

    # --- 1. Lemma 1.2 (s_n32a): single-source constraints shared by SymPy Farkas & Z3 QF_NIA ---
    ks, rs, ns, ts, gs, ss, ws = sp.symbols("k r n t g s w")
    sdqs, sdels, gpzs, s0s, hpzs, sds = sp.symbols("sdq sdel gpz s0 hpz sd")

    eq_w_32 = ((ks - 1) * gs - (ks - 2) * ts - sdels) - ws
    in_w_lb_32 = ws - (1 + rs - sdqs)
    in_sdel_32 = sdels - (ss * (gs - rs + 1) + sdqs)
    in_tg_32 = (ts - gs) - 1
    in_gr_32 = (gs - rs) - 1
    c_n32a = _assert_farkas_certificate(
        [(1, eq_w_32, "eq"), (1, in_w_lb_32, "ge"), (1, in_sdel_32, "ge"), (ks - 2, in_tg_32, "ge"), (ss - 1, in_gr_32, "ge")],
        [],
        [(ks, 3), (ss, 1)],
    )
    assert c_n32a == 3

    env32 = _mk_z3_env([ks, rs, gs, ts, ss, ws, sdqs, sdels])
    s_n32a = z3.SolverFor("QF_NIA")
    s_n32a.add(env32[ks] >= 3, env32[rs] >= 2, env32[ss] >= 1, env32[ss] <= env32[ks] - 2)
    s_n32a.add(_sympy_to_z3(eq_w_32, env32) == 0)
    for ineq in (in_w_lb_32, in_sdel_32, in_tg_32, in_gr_32):
        s_n32a.add(_sympy_to_z3(ineq, env32) >= 0)
    assert s_n32a.check() == z3.unsat

    # --- 2. Lemma 1.3(1) (s_ft): single-source constraints shared by SymPy Farkas & Z3 QF_NIA ---
    eq_w_ft = ((ks - 1) * gs - (ks - 2) * ts - sds) - ws
    in_w_ft = ws - (rs + 1)
    in_s0_ft = rs - s0s
    in_hpz_ft = (ts - gs - 1) - hpzs
    eq_gpz_ft = (s0s + hpzs) - gpzs
    in_gpz_ft = gpzs - gs
    in_tg_ft = (ts - 1) - gs
    c_ft = _assert_farkas_certificate(
        [
            (1, eq_w_ft, "eq"),
            (1, in_w_ft, "ge"),
            (1, in_s0_ft, "ge"),
            (1, in_hpz_ft, "ge"),
            (1, eq_gpz_ft, "eq"),
            (1, in_gpz_ft, "ge"),
            (ks - 3, in_tg_ft, "ge"),
        ],
        [sds],
        [(ks, 3)],
    )
    assert c_ft == 2

    env_ft = _mk_z3_env([ks, rs, ns, ts, gs, gpzs, s0s, hpzs, sds, ws])
    s_ft = z3.SolverFor("QF_NIA")
    s_ft.add(env_ft[ks] >= 3, env_ft[rs] >= 2, env_ft[ns] == env_ft[rs] + env_ft[ks], env_ft[ts] >= 2 * env_ft[ns] - 1, env_ft[sds] >= 0)
    for eq in (eq_w_ft, eq_gpz_ft):
        s_ft.add(_sympy_to_z3(eq, env_ft) == 0)
    for ineq in (in_w_ft, in_s0_ft, in_hpz_ft, in_gpz_ft, in_tg_ft):
        s_ft.add(_sympy_to_z3(ineq, env_ft) >= 0)
    assert s_ft.check() == z3.unsat

    # --- 3. Lemma 1.3(2) (s_m1): single-source constraints across ALL 5 subcases ---
    sss, bw0, bws, ds, sd_rem = sp.symbols("ss bw0 bws ds sd_rem")
    a0_0, a0_1, a0_rem, as_0, as_1, as_rem = sp.symbols("a0_0 a0_1 a0_rem as_0 as_1 as_rem")
    x11_0, x11_1, x11_rem, h00_0, h00_1, h00_rem = sp.symbols("x11_0 x11_1 x11_rem h00_0 h00_1 h00_rem")
    nn_m1 = [bw0, bws, ds, sd_rem, a0_0, a0_1, a0_rem, as_0, as_1, as_rem, x11_0, x11_1, x11_rem, h00_0, h00_1, h00_rem, s0s, sss]

    eq_n = ns - (rs + ks)
    eq_id0 = (s0s + ts - gs - ns) - (a0_0 + a0_1 + a0_rem + bw0)
    eq_ids = (sss + ts - gs - ns) - (as_0 + as_1 + as_rem + bws + ds)
    eq_h0 = (a0_0 + as_0 - x11_0 + h00_0) - (ts - gs - 1)
    eq_h1 = (a0_1 + as_1 - x11_1 + h00_1) - (ts - gs - 1)
    eq_hrem = (a0_rem + as_rem - x11_rem + h00_rem) - ((ks - 2) * (ts - gs - 1) + sd_rem)
    in_h0_ub = (rs - 1) - h00_0
    in_h1_ub = (rs - 1) - h00_1
    in_b21_0 = (as_0 - x11_0 + rs - s0s) - h00_0
    in_b21_1 = (as_1 - x11_1 + rs - s0s) - h00_1
    in_b21_r = (as_rem - x11_rem + (ks - 2) * (rs - s0s)) - h00_rem
    in_b12_0 = (a0_0 - x11_0 + rs - sss) - h00_0
    in_b12_1 = (a0_1 - x11_1 + rs - sss) - h00_1
    in_b12_r = (a0_rem - x11_rem + (ks - 2) * (rs - sss)) - h00_rem
    eq_h00_0 = h00_0
    eq_h00_1 = h00_1
    eq_s0_ss = s0s - sss
    in_s0_r1 = (rs - 1) - s0s
    in_s0_1 = 1 - s0s
    in_ss_1 = 1 - sss

    c_m1 = [
        # (0,0) s0 >= 2
        _assert_farkas_certificate(
            [
                (1, eq_id0, "eq"), (1, eq_ids, "eq"), (1, eq_h0, "eq"), (1, eq_h1, "eq"), (2, eq_n, "eq"),
                (-1, eq_h00_0, "eq"), (-1, eq_h00_1, "eq"), (1, eq_s0_ss, "eq"), (2, in_s0_r1, "ge"),
            ],
            nn_m1, [(ks, 3), (rs, 2)],
        ),
        # (0,0) s0 <= 1
        _assert_farkas_certificate(
            [
                (1, eq_id0, "eq"), (1, eq_ids, "eq"), (1, eq_h0, "eq"), (1, eq_h1, "eq"), (2, eq_n, "eq"),
                (1, eq_s0_ss, "eq"), (2, in_s0_1, "ge"), (1, in_h0_ub, "ge"), (1, in_h1_ub, "ge"),
            ],
            nn_m1, [(ks, 3), (rs, 2)],
        ),
        # (0,1)
        _assert_farkas_certificate(
            [
                (ks - 2, eq_id0, "eq"), (2, eq_ids, "eq"), (1, eq_h0, "eq"), (1, eq_h1, "eq"), (1, eq_hrem, "eq"),
                (ks, eq_n, "eq"), (1, in_b21_r, "ge"), (1, in_h0_ub, "ge"), (1, in_h1_ub, "ge"), (2, in_ss_1, "ge"),
            ],
            nn_m1, [(ks, 3), (rs, 2)],
        ),
        # (1,0)
        _assert_farkas_certificate(
            [
                (2, eq_id0, "eq"), (ks - 2, eq_ids, "eq"), (1, eq_h0, "eq"), (1, eq_h1, "eq"), (1, eq_hrem, "eq"),
                (ks, eq_n, "eq"), (1, in_b12_r, "ge"), (1, in_h0_ub, "ge"), (1, in_h1_ub, "ge"), (2, in_s0_1, "ge"),
            ],
            nn_m1, [(ks, 3), (rs, 2)],
        ),
        # (1,1)
        _assert_farkas_certificate(
            [
                (ks, eq_id0, "eq"), (ks, eq_ids, "eq"), (2, eq_h0, "eq"), (2, eq_h1, "eq"), (2, eq_hrem, "eq"),
                (2 * ks, eq_n, "eq"), (1, in_b21_0, "ge"), (1, in_b21_1, "ge"), (1, in_b21_r, "ge"),
                (1, in_b12_0, "ge"), (1, in_b12_1, "ge"), (1, in_b12_r, "ge"),
            ],
            nn_m1, [(ks, 3), (rs, 2)],
        ),
    ]
    assert c_m1 == [6, 4, 6, 6, 12]

    env_m1 = _mk_z3_env([ks, rs, ns, ts, gs] + nn_m1)
    s_m1 = z3.SolverFor("QF_NIA")
    b12, b21 = z3.Bools("b12 b21")
    s_m1.add(env_m1[ks] >= 3, env_m1[rs] >= 2, env_m1[ts] - env_m1[gs] >= 1)
    for v in nn_m1:
        s_m1.add(env_m1[v] >= 0)
    s_m1.add(env_m1[s0s] <= env_m1[rs], env_m1[sss] <= env_m1[rs])
    s_m1.add(env_m1[x11_0] <= env_m1[a0_0], env_m1[x11_0] <= env_m1[as_0])
    s_m1.add(env_m1[x11_1] <= env_m1[a0_1], env_m1[x11_1] <= env_m1[as_1])
    s_m1.add(env_m1[x11_rem] <= env_m1[a0_rem], env_m1[x11_rem] <= env_m1[as_rem])
    for eq in (eq_n, eq_id0, eq_ids, eq_h0, eq_h1, eq_hrem):
        s_m1.add(_sympy_to_z3(eq, env_m1) == 0)
    for ineq in (in_h0_ub, in_h1_ub):
        s_m1.add(_sympy_to_z3(ineq, env_m1) >= 0)
    for ineq in (in_b21_0, in_b21_1, in_b21_r):
        s_m1.add(z3.Implies(b21, _sympy_to_z3(ineq, env_m1) >= 0))
    for ineq in (in_b12_0, in_b12_1, in_b12_r):
        s_m1.add(z3.Implies(b12, _sympy_to_z3(ineq, env_m1) >= 0))
    s_m1.add(z3.Implies(z3.And(z3.Not(b12), z3.Not(b21), env_m1[s0s] >= 2), z3.And(_sympy_to_z3(eq_h00_0, env_m1) == 0, _sympy_to_z3(eq_h00_1, env_m1) == 0)))
    s_m1.add(z3.Implies(env_m1[s0s] == 0, z3.Not(b21)))
    s_m1.add(z3.Implies(z3.And(b21, z3.Not(b12)), _sympy_to_z3(in_ss_1, env_m1) >= 0))
    s_m1.add(z3.Implies(z3.And(b12, z3.Not(b21)), _sympy_to_z3(in_s0_1, env_m1) >= 0))
    s_m1.add(z3.Implies(z3.And(z3.Not(b12), z3.Not(b21)), z3.And(_sympy_to_z3(eq_s0_ss, env_m1) == 0, _sympy_to_z3(in_s0_r1, env_m1) >= 0)))
    assert s_m1.check() == z3.unsat

    # --- 4. Lemma 1.4 (s_ind): single-source constraints across ALL 4 subcases ---
    L, M1, bw1, bw2, d1, d2, sum_dp, err2, A0 = sp.symbols("L M1 bw1 bw2 d1 d2 sum_dp err2 A0")
    sa1, sa2, sx11, sh00, s1, s2 = sp.symbols("sa1 sa2 sx11 sh00 s1 s2")
    nn_ind = [M1, s1, s2, bw1, bw2, sum_dp, err2, sa1, sa2, sx11, sh00]

    eq_a0 = A0 - (s1 + ts - gs - ns - 1)
    eq_i1 = (s1 + ts - gs - ns) - (sa1 + bw1 + d1)
    eq_i2 = (s2 + ts - gs - ns + err2) - (sa2 + bw2 + d2)
    eq_ih = (sa1 + sa2 - sx11 + sh00) - (ks * (ts - gs - 1) + sum_dp)
    in_m1 = (rs - L) - M1
    in_err = L - err2
    in_d1, in_d2 = d1 - 1, d2 - 1
    in_ib21 = (sa2 - sx11 + ks * (M1 - s1 + 1)) - sh00
    in_ib12 = (sa1 - sx11 + ks * (rs - s2)) - sh00
    in_disj1 = ks * (rs - L) - sh00
    in_disj2 = ks * (rs + A0 + 1) - 2 * sh00
    in_rL = rs - (L + 1)
    in_s1_1 = 1 - s1
    in_s2_1 = 1 - s2

    m1_c = ks**2 - ks
    c_ind = [
        # Branch (1,1)
        _assert_farkas_certificate(
            [
                (ks, eq_i1, "eq"), (ks, eq_i2, "eq"), (2, eq_ih, "eq"), (2 * ks, eq_n, "eq"),
                (1, in_ib21, "ge"), (1, in_ib12, "ge"), (ks, in_m1, "ge"), (ks, in_err, "ge"),
                (ks, in_d1, "ge"), (ks, in_d2, "ge"),
            ],
            nn_ind, [(ks, 4), (L, 1), (d1, 1), (d2, 1), (rs, 2)],
        ),
        # Branch (0,1): s1 >= 1 (since s1 == 0 => ~b21) and s2 <= 1
        _assert_farkas_certificate(
            [
                (ks - 2, eq_i1, "eq"), (2, eq_i2, "eq"), (1, eq_ih, "eq"), (ks, eq_n, "eq"),
                (1, in_ib21, "ge"), (ks, in_m1, "ge"), (2, in_err, "ge"), (2, in_s2_1, "ge"),
                (ks - 2, in_d1, "ge"), (2, in_d2, "ge"),
            ],
            [M1, s2, bw1, bw2, sum_dp, err2, sa1, sa2, sx11, sh00],
            [(ks, 4), (L, 1), (s1, 1), (d1, 1), (d2, 1), (rs, 2)],
        ),
        # Branch (1,0) Disjunct 1
        _assert_farkas_certificate(
            [
                (m1_c, eq_i1, "eq"), (ks, eq_i2, "eq"), (ks, eq_ih, "eq"), (ks**2, eq_n, "eq"),
                (1, in_ib12, "ge"), (ks - 1, in_disj1, "ge"), (ks, in_err, "ge"),
                (m1_c, in_s1_1, "ge"), (m1_c, in_d1, "ge"), (ks, in_d2, "ge"),
            ],
            nn_ind, [(ks, 4), (L, 1), (d1, 1), (d2, 1), (rs, 2)],
        ),
        # Branch (1,0) Disjunct 2
        _assert_farkas_certificate(
            [
                (m1_c, eq_i1, "eq"), (2 * ks, eq_i2, "eq"), (2 * ks, eq_ih, "eq"), (2 * ks**2, eq_n, "eq"),
                (2, in_ib12, "ge"), (ks - 1, in_disj2, "ge"), (-(ks - 1) * ks, eq_a0, "eq"),
                (2 * ks, in_err, "ge"), (2 * ks, in_rL, "ge"), (m1_c + ks * (ks - 1), in_s1_1, "ge"),
                (m1_c, in_d1, "ge"), (2 * ks, in_d2, "ge"),
            ],
            nn_ind, [(ks, 4), (L, 1), (d1, 1), (d2, 1), (rs, 2)],
        ),
    ]
    assert c_ind == [28, 14, 60, 108]

    def _build_s_ind(min_k: int) -> z3.Solver:
        env = _mk_z3_env([ks, rs, L, ns, ts, gs, d1, d2, A0] + nn_ind)
        sind = z3.SolverFor("QF_NIA")
        ib12, ib21 = z3.Bools("b12 b21")
        if min_k == 3:
            sind.add(env[ks] == 3)
        else:
            sind.add(env[ks] >= min_k)
        sind.add(env[L] >= 1, env[ts] - env[gs] >= 1)
        for v in nn_ind:
            sind.add(env[v] >= 0)
        sind.add(z3.If(env[M1] == 0, env[s1] == 0, z3.If(env[M1] == 1, env[s1] <= 1, env[s1] <= env[M1] + 1)))
        sind.add(env[s2] <= env[rs], env[sx11] <= env[sa1], env[sx11] <= env[sa2])
        for eq in (eq_n, eq_a0, eq_i1, eq_i2, eq_ih):
            sind.add(_sympy_to_z3(eq, env) == 0)
        for ineq in (in_m1, in_err, in_d1, in_d2, in_rL):
            sind.add(_sympy_to_z3(ineq, env) >= 0)
        sind.add(z3.Implies(ib21, _sympy_to_z3(in_ib21, env) >= 0))
        sind.add(z3.Implies(ib12, _sympy_to_z3(in_ib12, env) >= 0))
        sind.add(z3.Implies(z3.Or(ib12, ib21), z3.Or(_sympy_to_z3(in_disj1, env) >= 0, _sympy_to_z3(in_disj2, env) >= 0)))
        sind.add(z3.Implies(env[s1] == 0, z3.Not(ib21)))
        sind.add(z3.Implies(z3.And(ib21, z3.Not(ib12)), _sympy_to_z3(in_s2_1, env) >= 0))
        sind.add(z3.Implies(z3.And(ib12, z3.Not(ib21)), _sympy_to_z3(in_s1_1, env) >= 0))
        sind.add(z3.Or(ib12, ib21))
        return sind

    assert _build_s_ind(4).check() == z3.unsat
    assert _build_s_ind(3).check() == z3.sat

    return {
        "verified": True,
        "sympy_farkas_branches": 11,
        "origin_constants": [c_n32a, c_ft] + c_m1 + c_ind,
        "elapsed_sec": round(time.time() - t0, 4),
    }


# =============================================================================
# Pillar 2: Complete |K| >= 5 Full-Top Extinction (ALL n >= 5, ALL t in N)
# =============================================================================


def verify_pillar2_k_ge_5_extinction() -> dict[str, Any]:
    """Verify Lemmas 2.1-2.2 via exhaustive bound-multiplier SymPy Farkas certificates AND Z3 QF_LIA cross-check."""
    t0 = time.time()

    # 1. Exhaustive SymPy Farkas closure of Lemma 2.1 (|K| >= 6, ALL r' >= 0) — 7 mutually exclusive &
    #    collectively exhaustive branches (r'=0; z0>=2; z_{0}>=2; heavy-edge matching |M| in {0,1,2,3}):
    rp = sp.Symbol("rp")
    zf6 = [sp.Symbol(f"zf6_{m}") for m in range(64)]
    bal6 = [sum((1 if ((m >> i) & 1) else -1) * zf6[m] for m in range(64)) for i in range(6)]
    sum_bal6 = sp.expand(sum(bal6))
    W6 = [sum(zf6[m] for m in range(64) if m.bit_count() == wt) for wt in range(7)]
    assert sp.expand(sum_bal6 - (-6 * W6[0] - 4 * W6[1] - 2 * W6[2] + 2 * W6[4] + 4 * W6[5] + 6 * W6[6])) == 0

    w1_masks = [m for m in range(64) if m.bit_count() == 1]
    w2_masks = [m for m in range(64) if m.bit_count() == 2]
    w4_masks = [m for m in range(64) if m.bit_count() == 4]
    w5_masks = [m for m in range(64) if m.bit_count() == 5]
    top_terms_r0 = (
        [(-1, sum_bal6, "eq")]
        + [(2, zf6[m] - 1, "ge") for m in w4_masks]
        + [(4, zf6[m] - 1, "ge") for m in w5_masks]
        + [(6, zf6[63] - 1, "ge")]
    )
    top_terms_rp = (
        [(-1, sum_bal6, "eq")]
        + [(2, zf6[m] - 1, "ge") for m in w4_masks]
        + [(4, zf6[m] - 1, "ge") for m in w5_masks]
        + [(6, zf6[63] - (rp + 1), "ge")]
    )
    # Case 0 (r' == 0): z0 == 0, all wt-1,2 <= 1
    c_k6_0 = _assert_farkas_certificate(
        top_terms_r0
        + [(-6, zf6[0], "eq")]
        + [(4, 1 - zf6[m], "ge") for m in w1_masks]
        + [(2, 1 - zf6[m], "ge") for m in w2_masks],
        [], [],
    )
    # Case 1 (r' >= 1, z0 >= 2): 6-chain forces all wt-1,2 == 0; z0 <= r'+1
    c_k6_1 = _assert_farkas_certificate(
        top_terms_rp
        + [(6, (rp + 1) - zf6[0], "ge")]
        + [(-4, zf6[m], "eq") for m in w1_masks]
        + [(-2, zf6[m], "eq") for m in w2_masks],
        [], [(rp, 1)],
    )
    # Case 2 (r' >= 1, z0 <= 1, WLOG z_{0} >= 2): 6-chain + union-closure force all other wt-1 == 0 & ALL wt-2 == 0
    c_k6_2 = _assert_farkas_certificate(
        top_terms_rp
        + [(6, 1 - zf6[0], "ge"), (4, (rp + 1) - zf6[1], "ge")]
        + [(-4, zf6[m], "eq") for m in w1_masks if m != 1]
        + [(-2, zf6[m], "eq") for m in w2_masks],
        [], [(rp, 1)],
    )
    # Case 3 (r' >= 1, z0 <= 1, all wt-1 <= 1, heavy-edge matching |M| == 0): all wt-2 <= 1
    c_k6_3 = _assert_farkas_certificate(
        top_terms_rp
        + [(6, 1 - zf6[0], "ge")]
        + [(4, 1 - zf6[m], "ge") for m in w1_masks]
        + [(2, 1 - zf6[m], "ge") for m in w2_masks],
        [], [(rp, 1)],
    )
    # Case 4 (r' >= 1, z0 <= 1, all wt-1 <= 1, WLOG M = {{0,1}} = {3}):
    #   z_{k} == 0 for k in {2..5}; 8 incident wt-2 edges == 0; 6 disjoint edges <= 1; z_{0,1} <= r'+1
    c_k6_4 = _assert_farkas_certificate(
        top_terms_rp
        + [(6, 1 - zf6[0], "ge")]
        + [(4, 1 - zf6[m], "ge") if (m & 3) else (-4, zf6[m], "eq") for m in w1_masks]
        + [
            (2, (rp + 1) - zf6[m], "ge")
            if m == 3
            else ((-2, zf6[m], "eq") if (m & 3).bit_count() == 1 else (2, 1 - zf6[m], "ge"))
            for m in w2_masks
        ],
        [], [(rp, 1)],
    )
    # Case 5 (r' >= 1, z0 <= 1, all wt-1 <= 1, WLOG M = {{0,1}, {2,3}} = {3, 12}):
    #   all wt-1 == 0; z_{4,5} = z_{48} <= 1; 12 incident edges == 0; z_3, z_12 <= r'+1
    c_k6_5 = _assert_farkas_certificate(
        top_terms_rp
        + [(6, 1 - zf6[0], "ge")]
        + [(-4, zf6[m], "eq") for m in w1_masks]
        + [
            (2, (rp + 1) - zf6[m], "ge")
            if m in (3, 12)
            else ((2, 1 - zf6[m], "ge") if m == 48 else (-2, zf6[m], "eq"))
            for m in w2_masks
        ],
        [], [(rp, 1)],
    )
    # Case 6 (r' >= 1, z0 <= 1, all wt-1 <= 1, WLOG M = {{0,1}, {2,3}, {4,5}} = {3, 12, 48}):
    #   all wt-1 == 0; 12 other wt-2 edges == 0; z_3, z_12, z_48 <= r'+1
    c_k6_6 = _assert_farkas_certificate(
        top_terms_rp
        + [(6, 1 - zf6[0], "ge")]
        + [(-4, zf6[m], "eq") for m in w1_masks]
        + [(2, (rp + 1) - zf6[m], "ge") if m in (3, 12, 48) else (-2, zf6[m], "eq") for m in w2_masks],
        [], [(rp, 1)],
    )
    k6_origin_consts = [c_k6_0, c_k6_1, c_k6_2, c_k6_3, c_k6_4, c_k6_5, c_k6_6]
    assert k6_origin_consts == [6, 54, 52, 6, 36, 50, 48]

    # Independent Z3 QF_LIA cross-verification of Lemma 2.1 (r' == 0 and all r' >= 1)
    for r_lb in (0, 1):
        sol = z3.SolverFor("QF_LIA")
        r = z3.Int("r")
        zf = [z3.Int(f"zf_{m}") for m in range(64)]
        sol.add(r == 0 if r_lb == 0 else r >= 1)
        for m in range(64):
            pc = m.bit_count()
            if pc == 6:
                sol.add(zf[m] >= r + 1)
            elif pc in (4, 5):
                sol.add(zf[m] >= 1)
            elif pc == 3:
                sol.add(zf[m] >= 0)
            elif pc in (1, 2):
                sol.add(zf[m] >= 0, zf[m] <= r + 1)
            else:
                sol.add(zf[0] >= 0, zf[0] <= (0 if r_lb == 0 else r + 1))
        for a in range(1, 64):
            if a.bit_count() <= 2:
                for b in range(a + 1, 64):
                    if b.bit_count() <= 2 and (a | b) not in (a, b):
                        sol.add(z3.Implies(z3.And(zf[a] >= 1, zf[b] >= 1), zf[a | b] >= 1))
        for q in range(64):
            if q.bit_count() == 2:
                for p in range(64):
                    if p.bit_count() == 3 and (q & p) == q:
                        sol.add(z3.Implies(zf[p] >= 1, zf[q] <= 1))
            elif q.bit_count() == 1:
                for p in range(64):
                    if p.bit_count() in (2, 3) and (q & p) == q:
                        sol.add(z3.Implies(zf[p] >= 1, zf[q] <= 1))
        for p in range(1, 64):
            if p.bit_count() in (1, 2, 3):
                sol.add(z3.Implies(zf[p] >= 1, zf[0] <= 1))
        for i in range(6):
            sol.add(sum(zf[m] for m in range(64) if (m >> i) & 1) == sum(zf[m] for m in range(64) if not ((m >> i) & 1)))
        assert sol.check() == z3.unsat

    # 2. Exhaustive bound-multiplier SymPy Farkas closure of Lemma 2.2 (|K| = 5, ALL r >= 0):
    rs5 = sp.Symbol("r")
    zf5 = [sp.Symbol(f"zf5_{p}") for p in range(32)]
    bal5 = [sum((1 if ((p >> i) & 1) else -1) * zf5[p] for p in range(32)) for i in range(5)]
    W5 = [sum(zf5[p] for p in range(32) if p.bit_count() == wt) for wt in range(6)]
    assert sp.expand(sum(bal5) - (-5 * W5[0] - 3 * W5[1] - W5[2] + W5[3] + 3 * W5[4] + 5 * W5[5])) == 0

    # Case 2.A (r == 0): z0 == 0, W1 <= 5, W2 <= 10, W3 >= 10, W4 >= 5, z31 >= 1 (origin const 5 > 0)
    c_k5_0 = _assert_farkas_certificate(
        [(-1, sum(bal5), "eq"), (-5, zf5[0], "eq")]
        + [(3, 1 - zf5[p], "ge") for p in range(32) if p.bit_count() == 1]
        + [(1, 1 - zf5[p], "ge") for p in range(32) if p.bit_count() == 2]
        + [(1, zf5[p] - 1, "ge") for p in range(32) if p.bit_count() == 3]
        + [(3, zf5[p] - 1, "ge") for p in range(32) if p.bit_count() == 4]
        + [(5, zf5[31] - 1, "ge")],
        [], [],
    )
    assert c_k5_0 == 5

    # Case 2.B (r >= 1, z_{0} >= 2 => z_{1..4} == 0, z_{0,j} == 0): exact integer Farkas 4*bal[0] + 7*sum(bal[1:])
    edges_1234 = [p for p in range(32) if p.bit_count() == 2 and not (p & 1)]
    in_z0 = 1 - zf5[0]
    in_n20a = [zf5[1 | e] - zf5[1] - zf5[e] + rs5 + 1 for e in edges_1234]
    in_wt3_no0 = [zf5[p] - 1 for p in range(32) if p.bit_count() == 3 and not (p & 1)]
    in_wt4_0 = [zf5[p] - 1 for p in range(32) if p.bit_count() == 4 and (p & 1)]
    in_z30 = zf5[30] - 1
    in_z31 = zf5[31] - (rs5 + 1)
    lhs_zero_k5 = 4 * bal5[0] + 7 * sum(bal5[1:])
    k5_case1_terms = (
        [(-1, lhs_zero_k5, "eq"), (32, in_z0, "ge")]
        + [(-18, zf5[1 << j], "eq") for j in range(1, 5)]
        + [(-10, zf5[1 | (1 << j)], "eq") for j in range(1, 5)]
        + [(4, expr, "ge") for expr in in_n20a]
        + [(10, expr, "ge") for expr in in_wt3_no0]
        + [(18, expr, "ge") for expr in in_wt4_0]
        + [(24, in_z30, "ge"), (32, in_z31, "ge")]
    )
    assert sp.expand(sum(lam * expr for lam, expr, _ in k5_case1_terms)) == -(8 * rs5 + 112)
    c_k5_1 = _assert_farkas_certificate(k5_case1_terms, [], [(rs5, 1)])
    assert c_k5_1 == 120

    # Case 2.C (r >= 1, ALL z_{i} <= 1): exact SymPy sandwich identity forcing ALL slacks == 0
    overlap_pairs = [
        (p, q) for p in range(32) if p.bit_count() == 2
        for q in range(p + 1, 32) if q.bit_count() == 2 and (p & q).bit_count() == 1
    ]
    assert len(overlap_pairs) == 30
    sum_n20_overlap = sum(zf5[p | q] - zf5[p] - zf5[q] + rs5 + 1 for p, q in overlap_pairs)
    assert sp.expand(sum_n20_overlap - (3 * W5[3] - 6 * W5[2] + 30 * (rs5 + 1))) == 0
    all_positive_slacks = (
        30 * (1 - zf5[0])
        + 18 * sum(1 - zf5[1 << i] for i in range(5))
        + 3 * sum(zf5[p] - 1 for p in range(32) if p.bit_count() == 3)
        + 18 * sum(zf5[p] - 1 for p in range(32) if p.bit_count() == 4)
        + 30 * (zf5[31] - (rs5 + 1))
        + sum_n20_overlap
    )
    assert sp.expand(6 * sum(bal5) - all_positive_slacks) == 0

    # Also keep Z3 QF_LIA conditional & unconditional checks for Lemma 2.2
    low_wt12 = [p for p in range(1, 32) if p.bit_count() in (1, 2)]
    for conditional_z0 in (False, True):
        for r_spec in (0, 1, 2, 3, 4, None):
            sk = z3.SolverFor("QF_LIA")
            zr, zt = z3.Ints("r t")
            sk.add(zr == r_spec if r_spec is not None else zr >= 5)
            zf_v = [z3.Int(f"zf_{p}") for p in range(32)]
            for p in range(32):
                sk.add(zf_v[p] >= 0)
            sk.add(sum(zf_v) == 2 * zt, zt >= 2 * (zr + 5) - 1)
            for bit in range(5):
                sk.add(sum(zf_v[p] for p in range(32) if (p >> bit) & 1) == zt)
            if conditional_z0:
                sk.add(zf_v[0] <= (0 if r_spec == 0 else zr + 1))
                sk.add(z3.Implies(z3.Or([zf_v[p] >= 1 for p in low_wt12]), zf_v[0] <= 1))
            else:
                sk.add(zf_v[0] <= (0 if r_spec == 0 else 1))
            sk.add(zf_v[31] >= zr + 1)
            for i in range(5):
                sk.add(zf_v[31 ^ (1 << i)] >= 1)
                for j in range(i + 1, 5):
                    sk.add(zf_v[31 ^ (1 << i) ^ (1 << j)] >= 1)
            for p in low_wt12:
                sk.add(zf_v[p] <= zr + 1)
            for i in range(5):
                pi = 1 << i
                sk.add(
                    z3.Implies(
                        zf_v[pi] >= 2,
                        z3.And(
                            [zf_v[1 << j] == 0 for j in range(5) if j != i]
                            + [zf_v[pi | (1 << j)] == 0 for j in range(5) if j != i]
                        ),
                    )
                )
            for p in range(32):
                if p.bit_count() <= 2:
                    for q in range(p + 1, 32):
                        if q.bit_count() <= 2 and (p | q) not in (p, q):
                            sk.add(zf_v[p | q] >= zf_v[p] + zf_v[q] - zr - 1)
            res = sk.check()
            if r_spec in (0, 1, 3):
                assert res == z3.unsat
            else:
                assert res == z3.sat
                devs = [zf_v[0] != 1, zf_v[31] != zr + 1, zt != 3 * zr + 16]
                for p in range(1, 32):
                    pc = p.bit_count()
                    if pc in (1, 3, 4):
                        devs.append(zf_v[p] != 1)
                    elif pc == 2:
                        devs.append(2 * zf_v[p] != zr + 2)
                sk.add(z3.Or(devs))
                assert sk.check() == z3.unsat

    # SymPy N20(c)-free closure of unique even-r (r >= 2) profile via N35(b)
    r_s, u_s = sp.symbols("r u")
    M = r_s**2 / 2 - r_s + 7
    assert sp.expand((3 * r_s**2 + 16 * r_s) - ((r_s - 2) + 5 * (r_s - 1) + 10 * (r_s**2 / 4 + r_s) + r_s)) == sp.expand(M)
    assert sp.expand(2 * M - r_s - ((r_s - sp.Rational(3, 2)) ** 2 + sp.Rational(47, 4))) == 0
    assert sp.expand((M - r_s) - ((r_s - 2) ** 2 / 2 + 5)) == 0
    poly_k5 = sp.Poly(sp.expand((27 * 4 * M * (M - r_s) - 16 * r_s**3).subs(r_s, 2 + u_s)), u_s)
    coeffs_k5 = [int(c) for c in poly_k5.all_coeffs()]
    assert coeffs_k5 == [27, 38, 552, 348, 3652] and all(c > 0 for c in coeffs_k5)

    return {"verified": True, "sympy_k5_coeffs": coeffs_k5, "elapsed_sec": round(time.time() - t0, 4)}


# =============================================================================
# Pillar 3: Analytic r >= 24 Extinction of K_eq_3 & ALL |K| = 4 Full-Top
# =============================================================================


def _exact_max_sigma_ic_cpsat(r: int, z: int) -> int:
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x_{s}") for s in range(1 << r)]
    m.Add(x[0] == 1)
    m.Add(sum(x) == z)
    for a in range(1, 1 << r):
        for b in range(a + 1, 1 << r):
            c = a & b
            if c not in (a, b):
                m.AddBoolOr([x[a].Not(), x[b].Not(), x[c]])
    rk = [m.NewIntVar(0, 2, f"rk_{s}") for s in range(1 << r)]
    m.Add(rk[0] == 0)
    for a in range(1, 1 << r):
        m.Add(rk[a] >= 1).OnlyEnforceIf(x[a])
        for b in range(a + 1, 1 << r):
            if (a & b) == a:
                m.Add(rk[b] >= rk[a] + 1).OnlyEnforceIf([x[a], x[b]])
    m.Maximize(sum(s.bit_count() * x[s] for s in range(1 << r)))
    sol = cp_model.CpSolver()
    sol.parameters.num_search_workers = 1
    assert sol.Solve(m) == cp_model.OPTIMAL
    return int(round(sol.ObjectiveValue()))


def _assert_structural_n35b_family(fam: list[int], n: int, s_crit: int, expected_rho_c: int) -> None:
    """Assert T0, H=5, separating, no-singletons, Full-Top on K={0..s-1}, d_xy>=n-1, C_u in F_K distinct, & rho_c."""
    u = (1 << n) - 1
    km = (1 << s_crit) - 1
    assert 0 not in fam and union_closure(fam) == fam
    assert poset_height(fam) == 5 and is_separating(fam, n)
    assert all(m.bit_count() >= 2 for m in fam)
    assert exact_rho_c(fam, km) == expected_rho_c
    for a in range(s_crit):
        assert (u ^ (1 << a)) in fam
        for b in range(a + 1, s_crit):
            assert (u ^ (1 << a) ^ (1 << b)) in fam
            assert sum(1 for m in fam if (m & ((1 << a) | (1 << b))) == 0) >= n - 1
    cu_seen = set()
    for v in range(s_crit, n):
        cu = 0
        for m in fam:
            if not ((m >> v) & 1):
                cu |= m
        assert (cu & km) == km and cu in fam
        cu_seen.add(cu)
    assert len(cu_seen) == n - s_crit


def verify_pillar3_r_ge_24_analytic() -> dict[str, Any]:
    """Verify Theorem N35(a)-(c): H<=3 IC (r=4,5 CP-SAT), SymPy, d_xy>=n-1 rho_c=1,2 guards, & ALL r>=24 UNSAT."""
    t0 = time.time()

    # Lemma 3.1 (N35a): SymPy exact completed squares + r in {4, 5} exhaustive CP-SAT validation
    r_s, b_s, d1_s, d2_s = sp.symbols("r b d1 d2")
    assert sp.expand((r_s + b_s * (r_s - b_s) - r_s * (b_s + 2) / 2) - (r_s**2 / 16 - (b_s - r_s / 4) ** 2)) == 0
    assert sp.expand((-r_s / 2 + d1_s * (r_s / 2 - d1_s)) - (r_s**2 / 16 - r_s / 2 - (d1_s - r_s / 4) ** 2)) == 0
    assert sp.expand(((d1_s - d2_s) * (r_s / 2 - d1_s)) - ((r_s - 2 * d2_s) ** 2 / 16 - (d1_s - (r_s + 2 * d2_s) / 4) ** 2)) == 0
    assert sp.expand(r_s + d1_s * r_s - r_s * (2 + 2 * d1_s) / 2) == 0

    for rv in (4, 5):
        for zv in range(1, 1 + rv + (rv * (rv - 1)) // 2 + 1):
            ex = _exact_max_sigma_ic_cpsat(rv, zv)
            ub = sigma_h3_ic_ub(rv, zv)
            assert ub >= ex and 16 * ex - 8 * rv * zv <= rv * rv and 16 * ub - 8 * rv * zv <= rv * rv

    # Negative controls proving T6 (rho_c >= 3) is INDIVIDUALLY load-bearing even when T0, H=5, separating,
    # no-singletons, C_x = U\{x}, T_xy = U\{x,y}, d_xy >= n - 1, and distinct C_u in F_K ALL hold!
    u7_n, rm4_n = 127, 15
    fam_rho1 = union_closure(
        [7, 15, 31, 63, rm4_n << 3]
        + [((rm4_n ^ (1 << u)) << 3) for u in range(4)]
        + [u7_n ^ 1, u7_n ^ 2, u7_n ^ 4, u7_n ^ 3, u7_n ^ 5, u7_n ^ 6]
    )
    _assert_structural_n35b_family(fam_rho1, 7, 3, expected_rho_c=1)
    bar_fk_rho1 = [(u7_n ^ a) >> 3 for a in fam_rho1 if (a & 7) == 7]
    assert sum(x.bit_count() for x in bar_fk_rho1) == 13 > sigma_top_fiber_ub(4, len(bar_fk_rho1))

    fam_rho2 = union_closure([3, 12, 25, 26, 49, 50, 52, 56, 120])
    _assert_structural_n35b_family(fam_rho2, 7, 3, expected_rho_c=2)
    bar_fk_rho2 = [(u7_n ^ a) >> 3 for a in fam_rho2 if (a & 7) == 7]
    assert sum(x.bit_count() for x in bar_fk_rho2) == 8 > sigma_top_fiber_ub(4, len(bar_fk_rho2))

    # Lemma 3.2 & 3.3 (N35b-c): SymPy zero-+4 cancellation + r>=30 polynomial + exact r=24..29 integers
    W1, r, d3, d4, e0 = sp.symbols("W1 r d3 d4 e0")
    for k in (1, 2, 3, 4):
        assert sp.simplify((W1 - k) ** 2 / k - (W1 - 4) ** 2 / 4 - (4 - k) * (W1**2 - 4 * k) / (4 * k)) == 0
    W1_expr = 2 * r + 4 + d3 + 2 * d4 + 2 * e0
    cancel = sp.expand((r * W1_expr / 2 - (W1_expr - 4) ** 2 / 4) + (r * d3 / 2 - 2 * r))
    assert sp.simplify(cancel - (-r * (d4 + e0) - (d3 + 2 * d4 + 2 * e0) ** 2 / 4)) == 0

    a, d, u = sp.symbols("a d u")
    b = r - a + d
    L = r**2 - 8 * r + 4 * r * d
    P = sp.expand(L * (L - 8 * b) - 64 * a * (a - 1) * b)
    poly_d = sp.Poly(P, d)
    c0, c1, c2 = poly_d.nth(0), poly_d.nth(1), poly_d.nth(2)
    assert sp.simplify(c2 - 16 * r * (r - 2)) == 0
    assert int(sp.diff(c1, a, 2)) == -128
    assert sp.simplify((4 * r**3 - 27 * a**2 * (r - a)) - (2 * r - 3 * a) ** 2 * (r + 3 * a)) == 0
    assert sp.simplify((L - 4 * b) - (4 * a + 4 * d * (r - 1) + r * (r - 12))) == 0

    L0 = r**2 - 8 * r
    c0_lb = sp.expand(27 * L0 * (L0 - 8 * r) - 256 * r**3)
    coeffs_c0 = [int(c) for c in sp.Poly(sp.expand(c0_lb.subs(r, 30 + u)), u).all_coeffs()]
    coeffs_c1_1 = [int(c) for c in sp.Poly(sp.expand(c1.subs(a, 1).subs(r, 30 + u)), u).all_coeffs()]
    coeffs_c1_r = [int(c) for c in sp.Poly(sp.expand(c1.subs(a, r).subs(r, 30 + u)), u).all_coeffs()]
    assert all(c > 0 for c in coeffs_c0 + coeffs_c1_1 + coeffs_c1_r)

    exact_r24_29: dict[int, int] = {}
    for rv in range(24, 30):
        max_8dtop = -10**18
        for av in range(1, rv + 1):
            for bv in range(rv - av, (rv * (rv - 1)) // 2 + rv + 1):
                sk = 0 if bv == 0 else min(av * bv, (bv + math.isqrt(bv * bv + 4 * av * (av - 1) * bv)) // 2)
                max_8dtop = max(max_8dtop, 8 * rv + 8 * sk - 4 * rv * (1 + av + bv))
        tot = 3 * rv * rv + 4 * rv - 16 + max_8dtop
        assert tot < 0
        exact_r24_29[rv] = tot
    assert [exact_r24_29[rv] for rv in range(24, 30)] == [-16, -33, -52, -73, -96, -121]

    return {"verified": True, "exact_r24_29": exact_r24_29, "elapsed_sec": round(time.time() - t0, 4)}


# =============================================================================
# Pillar 4: Flattened CP-SAT + Pure Z3 QF_LIA Dual-Solver Closure (68 Shards)
# =============================================================================


def build_minimal_fulltop_model(
    n: int,
    t_lo: int,
    t_hi: int,
    mode: str,
    *,
    avoid_lb_expr: Any = None,
    enforce_counterexample_balance: bool = True,
) -> tuple[cp_model.CpModel, list[cp_model.IntVar], cp_model.IntVar]:
    """Flattened minimal CP-SAT model containing ZERO historical heuristic cuts."""
    s_crit = 3 if mode == "K_eq_3" else 4
    r = n - s_crit
    km = (1 << s_crit) - 1
    p2 = (r * (r - 1)) // 2
    ub_h3 = 1 + r + p2

    m = cp_model.CpModel()
    t = m.NewIntVar(t_lo, t_hi, "t")

    if mode == "K_eq_3":
        z0_cap = 1 if r == 2 else (r + 1)
        zf = (
            [m.NewIntVar(0, z0_cap, "zf_0")]
            + [m.NewIntVar(1, ub_h3, f"zf_{p}") for p in range(1, 7)]
            + [m.NewIntVar(r + 1, ub_h3, "zf_7")]
        )
    else:
        zf = [
            m.NewIntVar(0, 1, "zf_0")
            if p == 0
            else (
                m.NewIntVar(0, r + 1, f"zf_{p}")
                if p.bit_count() == 1
                else (m.NewIntVar(1, ub_h3, f"zf_{p}") if p.bit_count() in (2, 3) else m.NewIntVar(r + 1, ub_h3, "zf_15"))
            )
            for p in range(16)
        ]

    if enforce_counterexample_balance:
        m.Add(sum(zf) == 2 * t)
        for bit in range(s_crit):
            m.Add(sum(zf[p] for p in range(1 << s_crit) if (p >> bit) & 1) == t)

    sig_tbl = [sigma_h3_ic_ub(r, z) for z in range(ub_h3 + 1)]
    top_tbl = [sigma_top_fiber_ub(r, z) for z in range(ub_h3 + 1)]
    sig: list[cp_model.IntVar] = []
    c2: dict[int, cp_model.IntVar] = {}
    for p in range(1 << s_crit):
        pc = p.bit_count()
        sv = m.NewIntVar(0, max(1, r * ub_h3), f"sig_{p}")
        sig.append(sv)
        if p == 0:
            if mode == "K_eq_3":
                if r == 2:
                    m.Add(sv == 0)
                else:
                    b0 = m.NewBoolVar("z0_eq_0")
                    m.Add(zf[0] == 0).OnlyEnforceIf(b0)
                    m.Add(zf[0] >= 1).OnlyEnforceIf(b0.Not())
                    m.Add(sv == 0).OnlyEnforceIf(b0)
                    m.Add(sv <= r)
            else:
                m.Add(sv <= max(0, r - 2) * zf[0])
        elif pc <= s_crit - 3:
            tbl = [0] + [
                max(0, r - 1) if zv == 1 else (max(0, 2 * r - 3) if zv == 2 else max(0, zv * r - (zv - 1) ** 2))
                for zv in range(1, r + 2)
            ]
            ubv = m.NewIntVar(0, max(tbl), f"lowub_{p}")
            m.AddElement(zf[p], tbl, ubv)
            m.Add(sv <= ubv)
        else:
            c2[p] = m.NewIntVar(0, p2, f"c2_{p}")
            b1 = m.NewBoolVar(f"z1_{p}")
            m.Add(zf[p] == 1).OnlyEnforceIf(b1)
            m.Add(zf[p] >= 2).OnlyEnforceIf(b1.Not())
            m.Add(sv == 0).OnlyEnforceIf(b1)
            m.Add(c2[p] == 0).OnlyEnforceIf(b1)
            m.Add(sv <= zf[p] - 1 + c2[p])
            tbl_use = top_tbl if p == km else sig_tbl
            sub = m.NewIntVar(0, max(1, max(tbl_use)), f"sigub_{p}")
            m.AddElement(zf[p], tbl_use, sub)
            m.Add(sv <= sub)

    if mode == "K_eq_3":
        v = [m.NewIntVar(0, p2, f"venn_{idx}") for idx in range(8)]
        m.Add(sum(v) == p2)
        for p in (1, 2, 4):
            m.Add(c2[p] == sum(v[idx] for idx in range(8) if idx & p))
        for p in (3, 5, 6):
            m.Add(c2[p] == sum(v[idx] for idx in range(8) if (idx & p) == p))
        m.Add(c2[7] == v[7])
        c3, c5 = m.NewIntVar(0, ub_h3, "c3"), m.NewIntVar(0, ub_h3, "c5")
        m.Add(c3 == zf[3] - 1)
        m.Add(c5 == zf[5] - 1)
        p35 = m.NewIntVar(0, ub_h3 * ub_h3, "p35")
        m.AddMultiplicationEquality(p35, [c3, c5])
        m.Add(p35 >= r)
    else:
        ge = [p for p in range(16) if p.bit_count() >= 2]
        for i, p in enumerate(ge):
            for q in ge[i + 1 :]:
                u = p | q
                if u not in (p, q):
                    m.Add(c2[p] + c2[q] <= p2 + c2[u])
        m.Add(c2[7] + c2[11] + c2[13] + c2[14] <= p2 + 3 * c2[15])
        for top in (7, 11, 13, 14):
            w2s = [p for p in ge if p.bit_count() == 2 and (p & top) == p]
            m.Add(sum(c2[p] for p in w2s) <= p2 + 2 * c2[top])
        for i in range(4):
            for j in range(i + 1, 4):
                m.Add(zf[(1 << i) | (1 << j)] >= zf[1 << i] + zf[1 << j] - r - 1)
        if mode == "K4_Triangle":
            for q in (1, 2, 4):
                m.Add(zf[q] <= zf[q | 8])
        elif mode == "K4_Star":
            for q in (2, 4, 8):
                m.Add(zf[1] <= zf[1 | q])
            for a in (2, 4, 8):
                for b in (2, 4, 8):
                    if a != b:
                        m.Add(zf[a] <= zf[a | b] + zf[1 | a | b] - 1)
        else:
            raise ValueError(mode)

    m.Add((r * t if avoid_lb_expr is None else avoid_lb_expr) <= sum(sig))
    return m, zf, t


def verify_pillar4_z3_qf_lia_shard(n: int, mode: str) -> None:
    """Independent pure QF_LIA Z3 cross-verification using verified upper-hull secants & exact prod35."""
    s_crit = 3 if mode == "K_eq_3" else 4
    r = n - s_crit
    km = (1 << s_crit) - 1
    p2 = (r * (r - 1)) // 2
    ub_h3 = 1 + r + p2
    t_lo, t_hi = 2 * n - 1, exact_ft_t_ceiling(n, mode)

    sol = z3.SolverFor("QF_LIA")
    t = z3.Int("t")
    sol.add(t >= t_lo, t <= t_hi)
    zf = [z3.Int(f"zf_{p}") for p in range(1 << s_crit)]
    if mode == "K_eq_3":
        sol.add(zf[0] >= 0, zf[0] <= (1 if r == 2 else r + 1))
        for p in range(1, 7):
            sol.add(zf[p] >= 1, zf[p] <= ub_h3)
        sol.add(zf[7] >= r + 1, zf[7] <= ub_h3)
    else:
        sol.add(zf[0] >= 0, zf[0] <= 1)
        for p in range(1, 16):
            pc = p.bit_count()
            if pc == 1:
                sol.add(zf[p] >= 0, zf[p] <= r + 1)
            elif pc in (2, 3):
                sol.add(zf[p] >= 1, zf[p] <= ub_h3)
            else:
                sol.add(zf[p] >= r + 1, zf[p] <= ub_h3)

    sol.add(sum(zf) == 2 * t)
    for bit in range(s_crit):
        sol.add(sum(zf[p] for p in range(1 << s_crit) if (p >> bit) & 1) == t)

    sig_dom = list(range(1, ub_h3 + 1))
    sig_segs = verified_upper_hull(sig_dom, [sigma_h3_ic_ub(r, z) for z in sig_dom])
    top_dom = list(range(r + 1, ub_h3 + 1))
    top_segs = verified_upper_hull(top_dom, [sigma_top_fiber_ub(r, z) for z in top_dom])
    low_dom = list(range(0, r + 2))
    low_vals = [0] + [
        max(0, r - 1) if zv == 1 else (max(0, 2 * r - 3) if zv == 2 else max(0, zv * r - (zv - 1) ** 2))
        for zv in range(1, r + 2)
    ]
    low_segs = verified_upper_hull(low_dom, low_vals)

    sig = [z3.Int(f"sig_{p}") for p in range(1 << s_crit)]
    c2: dict[int, z3.ArithRef] = {}
    for p in range(1 << s_crit):
        pc = p.bit_count()
        sol.add(sig[p] >= 0)
        if p == 0:
            if mode == "K_eq_3":
                if r == 2:
                    sol.add(sig[0] == 0)
                else:
                    sol.add(z3.Implies(zf[0] == 0, sig[0] == 0), sig[0] <= r)
            else:
                sol.add(sig[0] <= max(0, r - 2) * zf[0])
        elif pc <= s_crit - 3:
            for (x1, y1), (x2, y2) in low_segs:
                sol.add((x2 - x1) * sig[p] <= (x2 - x1) * y1 + (y2 - y1) * (zf[p] - x1))
        else:
            c2[p] = z3.Int(f"c2_{p}")
            sol.add(c2[p] >= 0, c2[p] <= p2)
            sol.add(z3.Implies(zf[p] == 1, z3.And(sig[p] == 0, c2[p] == 0)))
            sol.add(sig[p] <= zf[p] - 1 + c2[p])
            segs = top_segs if p == km else sig_segs
            if not segs:
                sol.add(sig[p] <= (sigma_top_fiber_ub(r, r + 1) if p == km else sigma_h3_ic_ub(r, 1)))
            for (x1, y1), (x2, y2) in segs:
                sol.add((x2 - x1) * sig[p] <= (x2 - x1) * y1 + (y2 - y1) * (zf[p] - x1))

    if mode == "K_eq_3":
        v = [z3.Int(f"v_{idx}") for idx in range(8)]
        for vv in v:
            sol.add(vv >= 0, vv <= p2)
        sol.add(sum(v) == p2)
        for p in (1, 2, 4):
            sol.add(c2[p] == sum(v[idx] for idx in range(8) if idx & p))
        for p in (3, 5, 6):
            sol.add(c2[p] == sum(v[idx] for idx in range(8) if (idx & p) == p))
        sol.add(c2[7] == v[7])
        # Exact integer-equivalent QF_LIA encoding of (zf[3] - 1) * (zf[5] - 1) >= r for zf[3], zf[5] >= 1, r >= 1
        sol.add(z3.Or([z3.And(zf[3] - 1 >= a, (zf[5] - 1) * a >= r) for a in range(1, r + 1)]))
    else:
        ge = [p for p in range(16) if p.bit_count() >= 2]
        for i, p in enumerate(ge):
            for q in ge[i + 1 :]:
                u = p | q
                if u not in (p, q):
                    sol.add(c2[p] + c2[q] <= p2 + c2[u])
        sol.add(c2[7] + c2[11] + c2[13] + c2[14] <= p2 + 3 * c2[15])
        for top in (7, 11, 13, 14):
            w2s = [p for p in ge if p.bit_count() == 2 and (p & top) == p]
            sol.add(sum(c2[p] for p in w2s) <= p2 + 2 * c2[top])
        for i in range(4):
            for j in range(i + 1, 4):
                sol.add(zf[(1 << i) | (1 << j)] >= zf[1 << i] + zf[1 << j] - r - 1)
        if mode == "K4_Triangle":
            for q in (1, 2, 4):
                sol.add(zf[q] <= zf[q | 8])
        else:
            for q in (2, 4, 8):
                sol.add(zf[1] <= zf[1 | q])
            for a in (2, 4, 8):
                for b in (2, 4, 8):
                    if a != b:
                        sol.add(zf[a] <= zf[a | b] + zf[1 | a | b] - 1)

    sol.add(r * t <= sum(sig))
    assert sol.check() == z3.unsat, f"Z3 QF_LIA failed UNSAT on ({mode}, n={n})"


def verify_pillar4_finite_closure(*, workers: int = 1, z3_crosscheck: bool = True) -> dict[str, Any]:
    """Run 6 model-invoking T6+d_xy soundness controls + 68 deterministic CP-SAT shards + 68 Z3 QF_LIA shards."""
    t0 = time.time()

    def _run_model_witness(fam: list[int], n: int, mode: str, expected_status: int) -> None:
        s_crit = 3 if mode == "K_eq_3" else 4
        km = (1 << s_crit) - 1
        zf_val = [sum(1 for a in fam if (a & km) == p) for p in range(1 << s_crit)]
        avoid_exact = sum(len(fam) - sum(1 for a in fam if (a >> u) & 1) for u in range(s_crit, n))
        zm, zf, t_v = build_minimal_fulltop_model(
            n, 1, len(fam) + 1, mode, avoid_lb_expr=avoid_exact, enforce_counterexample_balance=False
        )
        for p, v in enumerate(zf_val):
            zm.Add(zf[p] == v)
        zm.Add(t_v == max(1, len(fam) // 2))
        sol = cp_model.CpSolver()
        st = sol.Solve(zm)
        assert st == expected_status, f"Expected {expected_status}, got {sol.StatusName(st)} for {mode}"

    u7, rm4 = 127, 15
    # Controls 1-3 (Positive OPTIMAL witnesses): ALL satisfy H=5, separating, no-singletons,
    # d_xy >= n - 1, C_u in F_K distinct, AND exact rho_c == 3 (inside T6 domain!)
    w_k3 = union_closure([
        u7, u7 ^ 1, u7 ^ 2, u7 ^ 4, u7 ^ 3, u7 ^ 5, u7 ^ 6, rm4 << 3, (rm4 ^ 1) << 3, (rm4 ^ 2) << 3,
        *[kb | ((rm4 ^ (1 << u)) << 3) for kb in (1, 2, 4) for u in range(4)],
    ])
    _assert_structural_n35b_family(w_k3, 7, 3, expected_rho_c=3)
    _run_model_witness(w_k3, 7, "K_eq_3", cp_model.OPTIMAL)

    w_star = union_closure(
        [rm4 << 4]
        + [1 | ((rm4 ^ (1 << u)) << 4) for u in range(4)]
        + [q | ((rm4 ^ (1 << u)) << 4) for q in (2, 4, 8) for u in range(2)]
        + [p | ((rm4 ^ (1 << u)) << 4) for p in (3, 5, 9) for u in range(4)]
    )
    _assert_structural_n35b_family(w_star, 8, 4, expected_rho_c=3)
    assert sum(1 for a in w_star if (a & 15) == 1) == 5  # non-vacuous Star center
    _run_model_witness(w_star, 8, "K4_Star", cp_model.OPTIMAL)

    w_tri = union_closure(
        [rm4 << 4]
        + [8 | ((rm4 ^ (1 << u)) << 4) for u in range(4)]
        + [q | ((rm4 ^ (1 << u)) << 4) for q in (1, 2, 4) for u in range(2)]
        + [e | ((rm4 ^ (1 << u)) << 4) for e in (3, 5, 6) for u in range(4)]
    )
    _assert_structural_n35b_family(w_tri, 8, 4, expected_rho_c=3)
    _run_model_witness(w_tri, 8, "K4_Triangle", cp_model.OPTIMAL)

    # Controls 4a & 4b (Matched negative/positive orbit pair):
    #   T6+d_xy valid Star centered at bit 2 is rejected (INFEASIBLE) by K4_Triangle, AND accepted (OPTIMAL)
    #   by K4_Star once relabeled (swap bit 0 <-> bit 1 so Star center moves to bit 1).
    w_star_c2 = union_closure(
        [rm4 << 4]
        + [2 | ((rm4 ^ (1 << u)) << 4) for u in range(4)]
        + [1 | ((rm4 ^ (1 << u)) << 4) for u in range(3)]
        + [4 | ((rm4 ^ (1 << u)) << 4) for u in range(3)]
        + [8 | (rm4 << 4)]
        + [p | ((rm4 ^ (1 << u)) << 4) for p in (3, 6, 10) for u in range(4)]
    )
    _assert_structural_n35b_family(w_star_c2, 8, 4, expected_rho_c=3)
    _run_model_witness(w_star_c2, 8, "K4_Triangle", cp_model.INFEASIBLE)

    def _swap_bits_01(mask: int) -> int:
        b0, b1 = mask & 1, (mask >> 1) & 1
        return (mask & ~3) | (b1) | (b0 << 1)

    w_star_c2_relabeled = sorted(_swap_bits_01(m) for m in w_star_c2)
    _assert_structural_n35b_family(w_star_c2_relabeled, 8, 4, expected_rho_c=3)
    _run_model_witness(w_star_c2_relabeled, 8, "K4_Star", cp_model.OPTIMAL)

    # Control 5 (Negative model rejection): T6-violating (rho_c = 1, d_xy >= 6) witness rejected by K_eq_3 model
    fam_neg_r1 = union_closure(
        [7, 15, 31, 63, rm4 << 3]
        + [((rm4 ^ (1 << u)) << 3) for u in range(4)]
        + [u7 ^ 1, u7 ^ 2, u7 ^ 4, u7 ^ 3, u7 ^ 5, u7 ^ 6]
    )
    _assert_structural_n35b_family(fam_neg_r1, 7, 3, expected_rho_c=1)
    _run_model_witness(fam_neg_r1, 7, "K_eq_3", cp_model.INFEASIBLE)

    specs = (
        ("K_eq_3", range(5, 27)),
        ("K4_Star", range(5, 28)),
        ("K4_Triangle", range(5, 28)),
    )
    shard_count = 0
    z3_count = 0
    for mode, n_seq in specs:
        for n in n_seq:
            m, _, _ = build_minimal_fulltop_model(n, 2 * n - 1, exact_ft_t_ceiling(n, mode), mode)
            sol = cp_model.CpSolver()
            sol.parameters.max_time_in_seconds = 30.0
            sol.parameters.num_search_workers = workers
            sol.parameters.linearization_level = 2
            st = sol.StatusName(sol.Solve(m))
            assert st == "INFEASIBLE", f"({mode}, n={n}) returned {st}"
            shard_count += 1
            if z3_crosscheck:
                verify_pillar4_z3_qf_lia_shard(n, mode)
                z3_count += 1
    assert shard_count == 68
    return {
        "verified": True,
        "workers": workers,
        "shards_infeasible": shard_count,
        "z3_shards_unsat": z3_count,
        "soundness_controls": 6,
        "elapsed_sec": round(time.time() - t0, 4),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone Dual-Solver & Farkas Audit for Height-5 Frankl Conjecture")
    parser.add_argument("--workers", type=int, default=1, help="CP-SAT search workers (default: 1 deterministic)")
    parser.add_argument("--skip-z3-crosscheck", action="store_true", help="Skip 68-shard Z3 QF_LIA cross-check")
    args = parser.parse_args()

    t0 = time.time()
    p1 = verify_pillar1_nonfull_extinction()
    print(f"[Pillar 1] Nonfull Extinction (Single-Source {p1['sympy_farkas_branches']} SymPy Farkas + Z3 QF_NIA): PASSED in {p1['elapsed_sec']}s")
    p2 = verify_pillar2_k_ge_5_extinction()
    print(f"[Pillar 2] |K| >= 5 Full-Top Extinction (Exhaustive SymPy Farkas + Z3 QF_LIA cross-check): PASSED in {p2['elapsed_sec']}s")
    p3 = verify_pillar3_r_ge_24_analytic()
    print(f"[Pillar 3] Analytic r >= 24 Extinction (r=4,5 CP-SAT + SymPy + d_xy>=n-1 rho_c guards): PASSED in {p3['elapsed_sec']}s")
    p4 = verify_pillar4_finite_closure(workers=args.workers, z3_crosscheck=not args.skip_z3_crosscheck)
    print(
        f"[Pillar 4] Finite Closure ({p4['shards_infeasible']}/68 CP-SAT w={p4['workers']} INFEASIBLE, "
        f"{p4['z3_shards_unsat']}/68 Z3 QF_LIA UNSAT, {p4['soundness_controls']}/6 model controls): "
        f"PASSED in {p4['elapsed_sec']}s"
    )
    print(f"ALL 4 PILLARS PASSED in {round(time.time() - t0, 4)}s — ZERO height-5 minimal counterexamples exist.")


if __name__ == "__main__":
    main()
