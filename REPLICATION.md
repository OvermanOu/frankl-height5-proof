# Replication & Referee Verification Guide

This guide explains how any independent referee can reproduce and audit every mathematical theorem, symbolic Farkas certificate, analytic bound, soundness control, and finite-shard unsatisfiability proof reported in `paper/Frankl_Union_Closed_Height_Five.pdf`.

---

## 1. Software Requirements

Only standard Python, three well-known open-source symbolic/constraint packages, and (for formal kernel verification) standalone Lean 4 (`v4.36.0` with **zero** external Lake dependencies) are required (no local helper libraries, no `src/` imports):

- Python `>= 3.10` (reference run tested on `Python 3.12.10`, Windows 11 x64)
- `sympy>=1.12` (tested on `1.14.0`)
- `z3-solver>=4.12` (tested on Z3 `5.1.0`)
- `ortools>=9.8` (tested on `9.15.6755`)
- Lean `4.36.0` (`leanprover/lean4:v4.36.0`, zero Mathlib download required; 21 standalone modules)

Install in a clean virtual environment:

```bash
python -m pip install -r requirements.txt
```

---

## 2. One-Command Complete Audit

Run the self-contained audit script from the repository root and build the unconditional 21-module Lean 4 formalization:

```bash
python audit/standalone_height5_audit.py
cd lean && lake build
```

You can verify that the kernel axiom dependencies of all three unconditional main theorems lie strictly within the standard Lean core (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms, zero `native_decide`):

```bash
cd lean
lake env lean -e 'import FranklHeight5.Main
#print axioms FranklHeight5.tian_union_closed_height4
#print axioms FranklHeight5.frankl_union_closed_height5
#print axioms FranklHeight5.frankl_union_closed_height6_with_bottom'
```

Expected behavior (completes in ~24–26 seconds on a modern CPU):
- **Pillar 1 (`verify_pillar1_nonfull_extinction`)**: Runs `_assert_farkas_certificate` on all `11` single-source Farkas certificates (`s_n32a`, `s_ft`, 5 subcases of `s_m1`, 4 subcases of `s_ind`) with verified nonnegative inequality multipliers and origin constants `[3, 2, 6, 4, 6, 6, 12, 28, 14, 60, 108]`, and cross-checks all four systems via `_sympy_to_z3` in Z3 `QF_NIA` (including `s_ind` at `k == 3` returning `sat`).
- **Pillar 2 (`verify_pillar2_k_ge_5_extinction`)**: Runs `7` exhaustive heavy-matching Farkas certificates for $|K| \ge 6$ (`[6, 54, 52, 6, 36, 50, 48]`), `2` Farkas certificates for $|K| = 5$ Cases 2.A & 2.B (`[5, 120]`), the 30-pair sandwich polynomial identity (`6*sum(bal5)`), the even-$r$ quartic polynomial positivity `[27, 38, 552, 348, 3652]`, and Z3 `QF_LIA` cross-checks.
- **Pillar 3 (`verify_pillar3_r_ge_24_analytic`)**: Verifies exact completed-square identities in SymPy, exhaustively matches `sigma_h3_ic_ub` against `_exact_max_sigma_ic_cpsat` for $r \in \{4, 5\}$, verifies the two $n=7, d_{xy} \ge 6$ structural negative controls (`rho_c = 1` and `rho_c = 2`) violating `sigma_top_fiber_ub`, checks all $r \ge 30$ polynomial certificates in SymPy, and checks exact integer maxima `[-16, -33, -52, -73, -96, -121]` for $r \in \{24,\dots,29\}$.
- **Pillar 4 (`verify_pillar4_finite_closure`)**: Runs all `6` model-invoking `T6 + d_xy` soundness controls (`3 OPTIMAL`, matched orbit `4a INFEASIBLE` / `4b OPTIMAL`, `5 INFEASIBLE`), proves all `68` finite shards `INFEASIBLE` deterministically with single-threaded OR-Tools CP-SAT (`workers=1, linearization_level=2`), and independently proves all `68` shards `unsat` in pure Z3 `QF_LIA` (`verify_pillar4_z3_qf_lia_shard` with runtime-verified upper-convex-hull secants and exact `prod35` disjunction).

---

## 3. Regenerating & Inspecting Evidence Certificates

To regenerate every JSON and CSV certificate in `certificates/`:

```bash
python audit/generate_evidence_certificates.py
```

| Artifact | Contents & Correspondence to Paper |
| :--- | :--- |
| `certificates/environment_manifest.json` | Tool versions, determinism flags, SHA-256 of `audit/standalone_height5_audit.py`, and summary audit output. |
| `certificates/farkas_certificates.json` | Explicit $(\lambda_i, \mathrm{expr}_i, \mathrm{kind}_i)$ triples and expanded shifted polynomials for all `20` Farkas certificates (Section 3 Table 1 & Section 4) plus Lemma 4.2 Case 2.C sandwich, even-$r$ quartic, and Theorem 5.4 $r \ge 30$ polynomials. |
| `certificates/pillar3_analytic_table.json` | Exact CP-SAT vs `sigma_h3_ic_ub` table ($r=4,5$), exact $r=24..29$ values, and bitmask realizations of `fam_rho1` and `fam_rho2` (Remark 5.3). |
| `certificates/pillar4_soundness_controls.json` | Explicit integer bitmasks, `rho_c`, `min d_xy`, `zf` vectors, and CP-SAT verdicts for all `6` soundness controls (Section 6.3 Table 2). |
| `certificates/pillar4_68_shards_dual_solver.json` | Full per-shard CP-SAT branch/conflict counts, Z3 `QF_LIA` hull-cut counts, and wall-clock timings for all `68` finite shards. |
| `certificates/pillar4_68_shards_farkas_trees.json` | `414` exact pure-integer Branch-and-Bound Farkas leaf dual vectors covering all `68` shards (verified in Lean 4 kernel). |
| `certificates/pillar4_68_shards_summary.csv` | Tabular CSV version of `pillar4_68_shards_dual_solver.json` (Section 6.3 Table 3). |
| `lean/FranklHeight5/*.lean` | Unconditional 21-module standalone Lean 4 (`v4.36.0`, `0 sorry`, 0 custom axioms, zero `native_decide`) formalization of Tian's height-4 contract, Pillars 1--4 set-family bridges, 68-shard closure, and height-5 / height-6 main theorems. |
| `tools/export_pillar4_farkas_trees.py` | Standalone extractor exporting `pillar4_68_shards_farkas_trees.json` and `lean/FranklHeight5/Pillar4Certs.lean`. |
| `certificates/SHA256SUMS.txt` | SHA-256 digests of all repository artifacts for tamper verification. |

---

## 4. Cryptographic Integrity Check

The repository includes `.gitattributes` enforcing LF (`\n`) line endings on all text files (and binary handling for PDF/ZIP assets) so cross-platform clones (including Windows with `core.autocrlf=true`) preserve byte-exact SHA-256 digests.

Verify all checksums programmatically via Python (fails loudly on the first mismatch):

```bash
python -c "import hashlib, pathlib; root=pathlib.Path('.'); entries=[l.split(None, 1) for l in (root/'certificates/SHA256SUMS.txt').read_text('utf-8').splitlines() if l.strip()]; assert all(hashlib.sha256((root/p).read_bytes()).hexdigest()==h for h, p in entries), 'Checksum mismatch!'; print(f'VERIFIED {len(entries)}/{len(entries)} files')"
```

Or on Linux/macOS:

```bash
sha256sum -c certificates/SHA256SUMS.txt
```

---

## 5. Zenodo Permanent Archive & Deposit Tooling

The official release archive is permanently published on Zenodo under record `25139966` ([doi:10.5281/zenodo.25139966](https://doi.org/10.5281/zenodo.25139966)). To stage a future version or new draft deposit via the included uploader:

1. Obtain a Zenodo personal access token with `deposit:write` and `deposit:actions` scopes at <https://zenodo.org/account/settings/applications/tokens/new/>.
2. Run the draft uploader script (creates or updates an **unpublished Draft** deposit without publishing prematurely):

```bash
python tools/zenodo_deposit_draft.py --token YOUR_ZENODO_TOKEN --zip ../dist/frankl-height5-proof-zenodo-v1.0.0.zip
```
