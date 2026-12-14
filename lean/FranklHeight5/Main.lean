import FranklHeight5.Basic
import FranklHeight5.OrbitsAndControls
import FranklHeight5.Pillar1
import FranklHeight5.Pillar2
import FranklHeight5.Pillar3
import FranklHeight5.Pillar4
import FranklHeight5.Pillar4Bridge

/-!
# End-to-End Assembly of the Height-Five Frankl Proof

This top-level module provides the unconditional end-to-end formalization of
Frankl's union-closed sets conjecture for empty-set-free height `<= 5` (`HeightAtMost F 5`)
and height `<= 6` with bottom element (`0 in A`, `HeightAtMost A 6`), together with the
self-contained height `<= 4` theorem (`tian_union_closed_height4`), the four-pillar
elimination of minimal counterexamples, `rho_c(F) >= 3`, the 27/64 `2K_2`-free `K_4`
orbit classification, and all 68 Pillar 4 kernel certificates.
-/

namespace FranklHeight5

/-- Complete case split over every remaining structural regime of a height-5
    empty-set-free minimal counterexample `F` with critical set `K` (`|K| >= 3`). -/
inductive Height5CounterexampleBranch where
  | nonfullPair
      (m g : Nat) (eqStep : Nat → Bool)
      (hg_ge5 : g ≥ 5) (hstep0 : eqStep 0 = true)
      (hind : ∀ i : Nat, i < m → eqStep i = true → eqStep (i + 1) = true)
      (heq_collapse : (∀ i : Nat, i ≤ m → eqStep i = true) → g = 1)
  | fullTopKGe6
      (rp : Int) (zf : Nat → Int)
      (hrp : rp ≥ 0)
      (hbal : ∀ i, i < 6 → bal6 zf i = 0)
      (hnn : ∀ m, m < 64 → zf m ≥ 0)
      (htop : zf 63 ≥ rp + 1)
      (hw45 : ∀ m, m < 64 → pop6 m = 4 ∨ pop6 m = 5 → zf m ≥ 1)
      (hz0_r0 : rp = 0 → zf 0 = 0)
      (hz0_ub : zf 0 ≤ rp + 1)
      (hw12_ub : ∀ m, m < 64 → pop6 m = 1 ∨ pop6 m = 2 → zf m ≤ rp + 1)
      (h6_z0 : zf 0 ≥ 2 → ∀ m, m < 64 → pop6 m = 1 ∨ pop6 m = 2 → zf m = 0)
      (h6_w1 : ∀ i, i < 6 → zf (1 <<< i) ≥ 2 →
        (∀ j, j < 6 → j ≠ i → zf (1 <<< j) = 0) ∧
        (∀ m, m < 64 → pop6 m = 2 → zf m = 0))
      (h6_w2_w1 : ∀ e, e ∈ w6Masks 2 → zf e ≥ 2 →
        ∀ w, w ∈ w6Masks 1 → (w &&& e) = 0 → zf w = 0)
      (h6_w2_w2 : ∀ e, e ∈ w6Masks 2 → zf e ≥ 2 →
        ∀ q, q ∈ w6Masks 2 → q ≠ e → (q &&& e) ≠ 0 → zf q = 0)
  | fullTopKEq5
      (r S a b : Int) (zf : Nat → Int)
      (hr : r ≥ 0)
      (hbal : ∀ i, i < 5 → bal5 zf i = 0)
      (hz0_r0 : r = 0 → zf 0 = 0)
      (hz0_ub : zf 0 ≤ 1)
      (htop : zf 31 ≥ r + 1)
      (hw34 : ∀ m, m < 32 → pop5 m = 3 ∨ pop5 m = 4 → zf m ≥ 1)
      (hr0_w12 : r = 0 → ∀ m, m < 32 → pop5 m = 1 ∨ pop5 m = 2 → zf m ≤ 1)
      (hn20a_2b : ∀ i, i < 5 → zf (1 <<< i) ≥ 2 →
        (∀ j, j < 5 → j ≠ i → zf (1 <<< j) = 0 ∧ zf ((1 <<< i) ||| (1 <<< j)) = 0) ∧
        (∀ e ∈ w5Masks 2, (e &&& (1 <<< i)) = 0 → zf ((1 <<< i) ||| e) - zf (1 <<< i) - zf e + r + 1 ≥ 0))
      (hn20a_overlap : ∀ pq ∈ overlapPairs30, zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1 ≥ 0)
      (h_even_surplus :
        (r ≥ 1 → zf 0 = 1 → zf 31 = r + 1 →
          (∀ m ∈ w5Masks 1, zf m = 1) →
          (∀ m ∈ w5Masks 2, 2 * zf m = r + 2) →
          (∀ m ∈ w5Masks 3, zf m = 1) →
          (∀ m ∈ w5Masks 4, zf m = 1) →
          2 * S ≥ r * r - 2 * r + 14 ∧
          1 ≤ a ∧ a ≤ r ∧ 0 ≤ b ∧ b ≤ r - a ∧ S * (S - b) ≤ a * (a - 1) * b))
  | fullTopRGe24
      (r a b : Nat) (S : Int)
      (hr : r ≥ 24) (ha1 : a ≥ 1) (har : a ≤ r) (hblo : r - a ≤ b)
      (hbhi : r < 30 → b ≤ (a * (a - 1)) / 2 + (r - a))
      (hS_nn : S ≥ 0) (hb0 : b = 0 → S = 0) (hSab : S ≤ ((a * b : Nat) : Int))
      (hquad : (2 * S - (b : Int)) * (2 * S - (b : Int)) ≤
          ((b * b + 4 * a * (a - 1) * b : Nat) : Int))
      (htot : 3 * (r : Int) * (r : Int) + 4 * (r : Int) - 16 +
          (8 * ((r : Int) + S) - 4 * (r : Int) * (1 + (a : Int) + (b : Int))) ≥ 0)
  | fullTopFiniteShard
      (mode : P4Orbit) (n : Nat) (xs : List Int)
      (hbounds : (mode = .K_eq_3 ∧ 5 ≤ n ∧ n ≤ 26) ∨
                 (mode = .K4_Star ∧ 5 ≤ n ∧ n ≤ 27) ∨
                 (mode = .K4_Triangle ∧ 5 ≤ n ∧ n ≤ 27))
      (hxlen : xs.length = match mode with | .K_eq_3 => 32 | _ => 44)
      (hsat : RowsSat (buildShardRows n mode) xs)
      (hprod : mode = .K_eq_3 →
        xs.getD 4 0 ≥ 1 ∧ xs.getD 6 0 ≥ 1 ∧ (xs.getD 4 0 - 1) * (xs.getD 6 0 - 1) ≥ Int.ofNat (n - 3))

/-- Main Extinction Theorem: every regime of a height-5 minimal counterexample
    is impossible across Pillars 1–4. -/
theorem thm_frankl_height5_no_minimal_counterexample (b : Height5CounterexampleBranch) : False := by
  cases b with
  | nonfullPair m g eqStep hg_ge5 hstep0 hind heq_collapse =>
    exact thm_pillar1_nonfull_extinction m g eqStep hg_ge5 hstep0 hind heq_collapse
  | fullTopKGe6 rp zf hrp hbal hnn htop hw45 hz0_r0 hz0_ub hw12_ub h6_z0 h6_w1 h6_w2_w1 h6_w2_w2 =>
    exact prop_pillar2_k_ge_6_extinction rp zf hrp hbal hnn htop hw45 hz0_r0 hz0_ub hw12_ub h6_z0 h6_w1 h6_w2_w1 h6_w2_w2
  | fullTopKEq5 r S a b zf hr hbal hz0_r0 hz0_ub htop hw34 hr0_w12 hn20a_2b hn20a_overlap h_even_surplus =>
    exact thm_pillar2_k_eq_5_extinction r S a b zf hr hbal hz0_r0 hz0_ub htop hw34 hr0_w12 hn20a_2b hn20a_overlap h_even_surplus
  | fullTopRGe24 r a b S hr ha1 har hblo hbhi hS_nn hb0 hSab hquad htot =>
    exact thm_pillar3_r_ge_24_extinction r a b S hr ha1 har hblo hbhi hS_nn hb0 hSab hquad htot
  | fullTopFiniteShard mode n xs hbounds hxlen hsat hprod =>
    exact thm_pillar4_all_68_shards_unsat mode n xs hbounds hxlen hsat hprod

/-- Unconditional height-4 theorem (Tian's base theorem formalized directly from `Family`). -/
theorem tian_union_closed_height4 (F : Family) (hnd : F.Nodup) (hne : F ≠ [])
    (hno : EmptySetFree F) (huc : UnionClosed F) (hh : HeightAtMost F 4) :
    HasStrictMajority F :=
  thm_tian_height4 F hnd hne hno huc hh

/-- Unconditional height-5 Frankl theorem for empty-set-free union-closed families. -/
theorem frankl_union_closed_height5 (F : Family) (hnd : F.Nodup) (hne : F ≠ [])
    (hno : EmptySetFree F) (huc : UnionClosed F) (hh : HeightAtMost F 5) :
    HasStrictMajority F := by
  exact Classical.byContradiction fun hnot => by
    have hce : IsCounterexample 5 F := ⟨⟨hnd, hne, hno, huc⟩, hh, hnot⟩
    obtain ⟨M, hM⟩ := exists_minimal_counterexample 5 F hce
    exact thm_no_minimal_height5_counterexample M hM

/-- Unconditional height-6 with-bottom Frankl theorem (`0 ∈ A` and `H(A) ≤ 6`). -/
theorem frankl_union_closed_height6_with_bottom (A : Family) (hnd : A.Nodup)
    (huc : UnionClosed A) (h0 : 0 ∈ A) (hne : ∃ m ∈ A, m ≠ 0) (hA : HeightAtMost A 6) :
    HasMajority A := by
  let F := A.filter (fun m => m != 0)
  have hp := cor_height6_with_bottom_prep A hnd h0 hA
  have hF_nd : F.Nodup := hnd.filter _
  have hF_ne : F ≠ [] := by
    obtain ⟨m, hmA, hm0⟩ := hne
    intro hem
    have hmF : m ∈ F := List.mem_filter.mpr ⟨hmA, bne_iff_ne.mpr hm0⟩
    rw [hem] at hmF
    cases hmF
  have hF_uc : UnionClosed F := by
    intro a ha b hb
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    have habA : (a ||| b) ∈ A := huc a ha'.1 b hb'.1
    have ha0 : a ≠ 0 := bne_iff_ne.mp ha'.2
    have hab0 : (a ||| b) ≠ 0 := fun hor => ha0 (by
      apply Nat.eq_of_testBit_eq
      intro x
      have h1 := congrArg (fun n => n.testBit x) hor
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h1
      rw [Nat.zero_testBit]
      exact h1.1)
    exact List.mem_filter.mpr ⟨habA, bne_iff_ne.mpr hab0⟩
  have hstrict : HasStrictMajority F :=
    frankl_union_closed_height5 F hF_nd hF_ne hp.1 hF_uc hp.2.2.1
  exact cor_height6_with_bottom A hnd h0 hA hstrict

/-- Height-6 with-bottom reduction: if `0 in A`, `H(A) <= 6`, and `A \ {0}`
    satisfies strict majority, then `A` has an element of frequency >= `|A| / 2`. -/
theorem cor_frankl_height6_with_bottom (A : Family) (hnd : A.Nodup)
    (h0 : 0 ∈ A) (hA : HeightAtMost A 6)
    (hstrict : HasStrictMajority (A.filter (fun m => m != 0))) :
    HasMajority A :=
  cor_height6_with_bottom A hnd h0 hA hstrict

/-- Self-contained join-cover lower bound `rho_c(F) >= 3` via one- and two-generator deletion. -/
theorem thm_rho_c_ge_3_one (F : Family) (K t j : Nat)
    (hnd : F.Nodup) (hF : UnionClosed F) (hno : EmptySetFree F) (hh : HeightAtMost F 5)
    (hlen : F.length = 2 * t) (hji : JoinIrreducible F j)
    (hK : ∀ x, memBit x K = true → freq F x = t)
    (hnonK : ∀ x, memBit x K = false → freq F x < t)
    (hcov : subsetMask K j = true)
    (hred : HasStrictMajority (F.erase j)) : False :=
  lemma_rho_c_ge_3_one F K t j hnd hF hno hh hlen hji hK hnonK hcov hred

theorem thm_rho_c_ge_3_two (F : Family) (K t j1 j2 : Nat)
    (hnd : F.Nodup) (hF : UnionClosed F) (hno : EmptySetFree F) (hh : HeightAtMost F 5)
    (hlen : F.length = 2 * t) (hne : j1 ≠ j2)
    (hji1 : JoinIrreducible F j1) (hji2 : JoinIrreducible F j2)
    (hK : ∀ x, memBit x K = true → freq F x = t)
    (hnonK : ∀ x, memBit x K = false → freq F x < t)
    (hcov : ∀ x, memBit x K = true → memBit x j1 = true ∨ memBit x j2 = true)
    (hred : HasStrictMajority ((F.erase j1).erase j2)) : False :=
  lemma_rho_c_ge_3_two F K t j1 j2 hnd hF hno hh hlen hne hji1 hji2 hK hnonK hcov hred

/-- Exact `2K_2`-free two-orbit completeness on `K_4` (all 27/64 graphs embed into Star or Triangle). -/
theorem prop_k4_two_orbit_completeness : checkTwoOrbitClassification = true :=
  prop_two_orbit_classification

/-- Conjunction summarizing all finite kernel checks across Pillars 1–4 and all 7 controls. -/
theorem all_witnesses_and_certificates_verified :
    checkTwoOrbitClassification = true ∧
    (k3SatWitness.k = 3 ∧ (k3SatWitness.b12 = true ∨ k3SatWitness.b21 = true)) ∧
    [24, 25, 26, 27, 28, 29].map evalRMaxExcess = [-16, -33, -52, -73, -96, -121] ∧
    (List.range 23).all (fun i => checkHullForR (i + 1)) = true ∧
    k3Certs.all (checkShardEntry .K_eq_3) = true ∧
    k4StarCerts.all (checkShardEntry .K4_Star) = true ∧
    k4TriCerts.all (checkShardEntry .K4_Triangle) = true :=
  ⟨prop_two_orbit_classification, thm_s_ind_k3_sat, r24_29_exact_maxima_neg,
    all_hulls_r1_23_verified, pillar4_k3_all_22_verified,
    pillar4_k4_star_all_23_verified, pillar4_k4_tri_all_23_verified⟩

end FranklHeight5
