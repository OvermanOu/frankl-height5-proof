# Frankl's Union-Closed Sets Conjecture for Families of Height at Most Five

[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](#license)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](requirements.txt)
[![Dual-Solver Verified](https://img.shields.io/badge/Dual--Solver-SymPy%20%2B%20CP--SAT%20%2B%20Z3-2ea44f.svg)](audit/standalone_height5_audit.py)

Complete proof and zero-dependency dual-solver replication package establishing Frankl's union-closed sets conjecture unconditionally for all finite union-closed families of poset height at most five (empty-set-free convention, $H(\mathcal{F}) \le 5 \implies \exists x \in \bigcup \mathcal{F}$ with $|\mathcal{F}_x| > |\mathcal{F}|/2$), or equivalently $H(\mathcal{A}) \le 6$ when $\varnothing \in \mathcal{A}$.

- **Manuscript (PDF):** [paper/Frankl_Union_Closed_Height_Five.pdf](paper/Frankl_Union_Closed_Height_Five.pdf) (19 pages)
- **LaTeX Source:** [paper/Frankl_Union_Closed_Height_Five.tex](paper/Frankl_Union_Closed_Height_Five.tex)
- **Standalone Audit Script (zero external `src/` imports):** [audit/standalone_height5_audit.py](audit/standalone_height5_audit.py)

---

## Architecture of the Proof (Four Self-Contained Pillars)

Built strictly on discrete $0$-$1$ set-family arguments over Chenxiao Tian's empty-set-free height-four theorem and structural contract (`arXiv:2608.25147`, **T0--T4**, with $\rho_c(\mathcal{F}) \ge 3$ proved directly in Lemma 2.2 from **T0--T2** without invoking five-cover exclusion):

1. **Pillar 1 — Nonfull Critical-Pair Extinction (all $n, t$):**
   Eliminates all nonfull critical pairs across every ground-set size $n \ge 5$ and family size $|\mathcal{F}| = 2t$ via frequency-prefix induction, certified by **11 structurally bound SymPy Farkas identities** transcribed single-source into **Z3 `QF_NIA`**.
2. **Pillar 2 — Extinction of $|K| \ge 5$ All-Pairs Full-Top (all $n, t$):**
   Eliminates $|K| \ge 6$ (`7` exhaustive heavy-edge matching cases) and $|K| = 5$ (`3` cases + `30`-overlapping-pair sandwich identity forcing $2z_e = r + 2$ + quartic positivity) purely via **SymPy Farkas certificates** (zero Z3 black-box trust), cross-checked in **Z3 `QF_LIA`**.
3. **Pillar 3 — Analytic Extinction of $|K| \in \{3, 4\}$ for All $r \ge 24$ (all $t$):**
   Combines a universal $r^2/16$ intersection-closed surplus law, a singleton-atom linear-hypergraph Cauchy--Schwarz top-fiber bound driven by $\rho_c \ge 3$ (with explicit $d_{xy} \ge n - 1$ negative controls at $\rho_c \in \{1, 2\}$), and zero-excess weight-$1/3$ cancellation, closing all $r \ge 30$ symbolically and $r \in \{24,\dots,29\}$ exactly (`[-16, -33, -52, -73, -96, -121]`).
4. **Pillar 4 — Two-Orbit Classification and Finite Closure ($r \le 23$, all $t$):**
   Shows all $27$ $2K_2$-free subgraphs of $K_4$ embed into `K4_Star` or `K4_Triangle` and certifies all **68 finite shards** (`K_eq_3` $n=5..26$, `K4_Star` $n=5..27$, `K4_Triangle` $n=5..27$) empty deterministically via single-threaded **OR-Tools CP-SAT** (`68/68 INFEASIBLE`, `workers=1`, `linearization_level=2`, `10.8150s`) and independently via pure **Z3 `QF_LIA`** with runtime-verified upper-convex-hull secants and exact integer-equivalent `prod35` (`68/68 unsat`, `7.1198s`), audited by **6 model-invoking soundness controls**.

---

## Repository Layout

```text
frankl-height5-proof/
├── paper/
│   ├── Frankl_Union_Closed_Height_Five.tex   # Journal-grade amsart LaTeX source
│   └── Frankl_Union_Closed_Height_Five.pdf   # Compiled 19-page manuscript
├── audit/
│   ├── standalone_height5_audit.py           # Zero-dependency self-contained 4-pillar audit
│   └── generate_evidence_certificates.py     # Deterministic JSON/CSV certificate exporter
├── certificates/
│   ├── environment_manifest.json             # Exact Python / SymPy / Z3 / OR-Tools versions
│   ├── farkas_certificates.json              # 20 structurally bound Farkas certificates + identities
│   ├── pillar3_analytic_table.json           # r=4,5 exact IC table, r=24..29, rho_c=1,2 witnesses
│   ├── pillar4_soundness_controls.json       # 6 T6+d_xy model-invoking witness bitmasks & verdicts
│   ├── pillar4_68_shards_dual_solver.json    # Complete dual-solver trace for all 68 finite shards
│   ├── pillar4_68_shards_summary.csv         # Compact CSV table of the 68 shards
│   └── SHA256SUMS.txt                        # Cryptographic checksums for every repository artifact
├── tools/
│   └── zenodo_deposit_draft.py               # Automated Zenodo pre-reserved DOI & draft uploader
├── CITATION.cff
├── LICENSE
├── REPLICATION.md
├── README.md
├── requirements.txt
└── .zenodo.json
```

---

## Quick Reproduction

```bash
pip install -r requirements.txt
python audit/standalone_height5_audit.py
```

To regenerate all JSON/CSV evidence certificates from scratch:

```bash
python audit/generate_evidence_certificates.py
```

See [REPLICATION.md](REPLICATION.md) for theorem-to-code mapping, checksum verification, and Zenodo archival instructions.

---

## Citation

If you use this proof or replication package, please cite:

```bibtex
@misc{Ou2026FranklHeight5,
  author       = {Ou, Overman},
  title        = {Frankl's Union-Closed Sets Conjecture for Families of Height at Most Five},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/OvermanOu/frankl-height5-proof}}
}
```

## License

Dual-licensed for maximum academic reuse: software and verification scripts under the **MIT License**, and the manuscript, documentation, and generated certificate datasets under **CC-BY-4.0**. See [LICENSE](LICENSE).
