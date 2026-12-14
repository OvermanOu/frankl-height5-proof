import FranklHeight5.Pillar2Bridge
import FranklHeight5.Pillar3

/-!
# Pillar 3 Bridge: `r ≤ 23` Bound for Height-5 Minimal Counterexamples

Connects `MinimalCounterexample 5 F` (`F : Family`) to the Pillar 3 analytic
bounds and extinction theorem in `FranklHeight5.Pillar3` and `FranklHeight5.ICFiber`:
- `lem_fiber_h3_of_codim_le_2`: `0 ∈ A_p` and `HeightAtMost A_p 3` for codimension `≤ 2` fibers
- `lem_k3_p0_avoid_ub`: `p = 0` avoidance upper bound when `|K| = 3`
- `thm_r_le_23`: `maskCard (sdiffMask (unionAll F) (critMask F t)) ≤ 23`
-/

namespace FranklHeight5

/-! ## Local Bitmask, List, and Counterexample Helpers -/

private theorem bits_ge1_p3 {m : Nat} (h : maskCard m ≥ 1) :
    ∃ x, memBit x m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | x :: _ => exact ⟨x, mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem bits_ge2_p3 {m : Nat} (h : maskCard m ≥ 2) :
    ∃ x y, x ≠ y ∧ memBit x m = true ∧ memBit y m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_] => unfold maskCard at h; rw [hL] at h; simp at h
  | x :: y :: _ =>
    have hnd := maskElems_nodup m; rw [hL] at hnd
    have hne : x ≠ y := fun heq => (List.nodup_cons.mp hnd).1 (by rw [heq]; simp)
    exact ⟨x, y, hne, mem_maskElems.mp (by rw [hL]; simp), mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem bits_ge3_p3 {m : Nat} (h : maskCard m ≥ 3) :
    ∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ memBit x m = true ∧ memBit y m = true ∧ memBit w m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_, _] => unfold maskCard at h; rw [hL] at h; simp at h
  | x :: y :: w :: _ =>
    have hnd := maskElems_nodup m; rw [hL] at hnd
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    refine ⟨x, y, w, fun heq => h1.1 (by rw [heq]; simp), fun heq => h1.1 (by rw [heq]; simp),
      fun heq => h2.1 (by rw [heq]; simp), mem_maskElems.mp (by rw [hL]; simp),
      mem_maskElems.mp (by rw [hL]; simp), mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem getD_append_left_p3 {α : Type} {L1 L2 : List α} {i : Nat} (d : α)
    (hi : i < L1.length) :
    (L1 ++ L2).getD i d = L1.getD i d := by
  induction L1 generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getD_append_right_p3 {α : Type} {L1 L2 : List α} {i : Nat} (d : α)
    (hi : L1.length ≤ i) :
    (L1 ++ L2).getD i d = L2.getD (i - L1.length) d := by
  induction L1 generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.length_cons] at hi ⊢
      simpa [Nat.succ_sub_succ_eq_sub] using ih (by omega)

private theorem getD_mem_of_lt_p3 {α : Type} {L : List α} {i : Nat} (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' => exact List.mem_cons_of_mem _ (ih (by simp at hi; omega))

private theorem nodup_append_of_disjoint_p3 {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hd : ∀ x ∈ L1, x ∉ L2) : (L1 ++ L2).Nodup := by
  induction L1 with
  | nil => simpa using h2
  | cons a t ih =>
    have ha := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    refine ⟨⟨ha.1, hd a (by simp)⟩, ih ha.2 (fun x hx => hd x (by simp [hx]))⟩

private theorem exists_mem_ne_p3 {L : List Nat} (hnd : L.Nodup)
    (hlen : L.length ≥ 2) (m : Nat) : ∃ x ∈ L, x ≠ m := by
  cases L with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b _ =>
      by_cases ha : a = m
      · have hnd' := List.nodup_cons.mp hnd
        exact ⟨b, by simp, fun hb => hnd'.1 (by rw [ha, ← hb]; simp)⟩
      · exact ⟨a, by simp, ha⟩

private theorem strict_lift_or_p3 {R' m a b : Nat} (ha : subsetMask a R' = true)
    (hb : subsetMask b R' = true) (hm : (R' &&& m) = 0) (hab : strictSubsetMask a b = true) :
    strictSubsetMask (a ||| m) (b ||| m) = true := by
  rw [strictSubsetMask_iff] at hab ⊢
  refine ⟨fun heq => hab.1 ?_, or_subsetMask_iff.mpr ⟨subsetMask_trans hab.2 (subsetMask_or_left _ _),
    subsetMask_or_right _ _⟩⟩
  apply mask_ext.mp; intro z
  have hz := congrArg (memBit z) heq
  simp only [memBit_or] at hz
  by_cases hzm : memBit z m = true
  · have ha0 : memBit z a = false := by
      cases h : memBit z a <;> simp_all
      have := congrArg (memBit z) hm
      rw [memBit_and, memBit_zero, memBit_of_subsetMask ha h, hzm] at this; cases this
    have hb0 : memBit z b = false := by
      cases h : memBit z b <;> simp_all
      have := congrArg (memBit z) hm
      rw [memBit_and, memBit_zero, memBit_of_subsetMask hb h, hzm] at this; cases this
    rw [ha0, hb0]
  · simp [hzm] at hz; exact hz

private theorem crit_mem_U_p3 {F : Family} {t x : Nat} (hxK : memBit x (critMask F t) = true) :
    memBit x (unionAll F) = true :=
  ((memBit_critMask_iff F t x).mp hxK).1

private theorem coatom_mem_p3 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x : Nat} (hxK : memBit x (critMask F t) = true) :
    sdiffMask (unionAll F) (1 <<< x) ∈ F := by
  have ht9 := lem_min5_t_ge_9 hF hlen
  have ⟨_, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  rw [← thm_critical_coatom hF hlen hle hxK]
  exact maxAvoid_mem hF.1.1.2.2.2 (by omega)

private theorem topAvoid_union_mem_p3 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y) :
    sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)) ∈ F := by
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  have hmem := (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1
  rw [thm_all_pairs_full_top hF hlen hle hxK hyK hne] at hmem
  exact (List.mem_filter.mp hmem).1

private theorem exists_ji_hitting {F : Family} (A : Nat) (hAF : A ∈ F)
    {x : Nat} (hxA : memBit x A = true) :
    ∃ J, J ∈ F ∧ JoinIrreducible F J ∧ subsetMask J A = true ∧ memBit x J = true := by
  have hdecomp := lem_ji_decomp (maskCard A) A hAF (Nat.le_refl _)
  rw [hdecomp, memBit_unionAll, List.any_eq_true] at hxA
  rcases hxA with ⟨J, hJ_mem, hxJ⟩
  have hJ' := List.mem_filter.mp hJ_mem
  have hJp := (Bool.and_eq_true _ _).mp hJ'.2
  exact ⟨J, hJ'.1, (isJI_iff F J).mp hJp.1, hJp.2, hxJ⟩

private theorem r_mem_fiberTrace_of_codim_le_2 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K p : Nat} (hK : K = critMask F t)
    (hpK : subsetMask p K = true) (hcodim : maskCard (sdiffMask K p) ≤ 2) :
    sdiffMask (unionAll F) K ∈ fiberTrace F K p := by
  let U := unionAll F
  let R := sdiffMask U K
  rw [fiberTrace_mem_iff hpK]
  refine ⟨subsetMask_refl R, ?_⟩
  have hKU : subsetMask K U = true := subsetMask_iff.mpr fun z hz => crit_mem_U_p3 (hK ▸ hz)
  have hDsub : subsetMask (sdiffMask K p) K = true := subsetMask_sdiff_left K p
  by_cases hc0 : maskCard (sdiffMask K p) = 0
  · have hD0 : sdiffMask K p = 0 := Classical.byContradiction fun hne => by
      have := maskCard_pos_iff.mpr hne; omega
    have hp_eq : p = K := by
      have := or_sdiffMask_of_subset hpK
      rw [hD0] at this; simpa using this
    rw [hp_eq]
    have hRU : (R ||| K) = U := by
      have := or_sdiffMask_of_subset hKU
      simpa [Nat.or_comm] using this
    rw [hRU]
    exact unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
  · by_cases hc1 : maskCard (sdiffMask K p) = 1
    · obtain ⟨x, hxD⟩ := bits_ge1_p3 (m := sdiffMask K p) (by omega)
      have hxK : memBit x (critMask F t) = true := hK ▸ memBit_of_subsetMask hDsub hxD
      have hDeq : sdiffMask K p = 1 <<< x := by
        refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
          (by rw [maskCard_one_shiftLeft, hc1])).symm
        rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
      have heq : (R ||| p) = sdiffMask U (1 <<< x) := by
        apply mask_ext.mp; intro z
        dsimp only [R, U]
        rw [memBit_or, memBit_sdiffMask, memBit_sdiffMask, memBit_one_shiftLeft]
        by_cases hzx : z = x
        · subst hzx
          have hxS : memBit z K = true := memBit_of_subsetMask hDsub hxD
          have hxp : memBit z p = false := by
            rw [memBit_sdiffMask, Bool.and_eq_true] at hxD; simpa using hxD.2
          simp [hxS, hxp]
        · have hzD : memBit z (sdiffMask K p) = false := by
            rw [hDeq, memBit_one_shiftLeft]; simp [hzx]
          rw [memBit_sdiffMask] at hzD
          by_cases hzK : memBit z K = true
          · have hzp : memBit z p = true := by
              cases hp : memBit z p <;> simp [hzK, hp] at hzD ⊢
            simp [hzK, hzp, crit_mem_U_p3 (hK ▸ hzK), hzx]
          · have hzp : memBit z p = false := by
              cases hp : memBit z p with
              | false => rfl
              | true => exact absurd (memBit_of_subsetMask hpK hp) hzK
            simp [hzK, hzp, hzx]
      rw [heq]; exact coatom_mem_p3 hF hlen hle hxK
    · have hc2 : maskCard (sdiffMask K p) = 2 := by omega
      obtain ⟨x, y, hxy, hxD, hyD⟩ := bits_ge2_p3 (m := sdiffMask K p) (by omega)
      have hxK : memBit x (critMask F t) = true := hK ▸ memBit_of_subsetMask hDsub hxD
      have hyK : memBit y (critMask F t) = true := hK ▸ memBit_of_subsetMask hDsub hyD
      have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
        apply mask_ext.mp; intro z
        rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
        by_cases hzx : z = x <;> simp [hzx, hxy]
      have hDeq : sdiffMask K p = (1 <<< x) ||| (1 <<< y) := by
        refine (eq_of_subset_of_maskCard_eq (or_subsetMask_iff.mpr ⟨?_, ?_⟩)
          (by rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft, hc2])).symm
        · rw [subsetMask_iff]; intro z hz
          rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
        · rw [subsetMask_iff]; intro z hz
          rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hyD
      have heq : (R ||| p) = sdiffMask U ((1 <<< x) ||| (1 <<< y)) := by
        apply mask_ext.mp; intro z
        dsimp only [R, U]
        rw [memBit_or, memBit_sdiffMask, memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        by_cases hzx : z = x
        · subst hzx
          have hxS : memBit z K = true := memBit_of_subsetMask hDsub hxD
          have hxp : memBit z p = false := by
            rw [memBit_sdiffMask, Bool.and_eq_true] at hxD; simpa using hxD.2
          simp [hxS, hxp]
        · by_cases hzy : z = y
          · subst hzy
            have hyS : memBit z K = true := memBit_of_subsetMask hDsub hyD
            have hyp : memBit z p = false := by
              rw [memBit_sdiffMask, Bool.and_eq_true] at hyD; simpa using hyD.2
            simp [hyS, hyp]
          · have hzD : memBit z (sdiffMask K p) = false := by
              rw [hDeq, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]; simp [hzx, hzy]
            rw [memBit_sdiffMask] at hzD
            by_cases hzK : memBit z K = true
            · have hzp : memBit z p = true := by
                cases hp : memBit z p <;> simp [hzK, hp] at hzD ⊢
              simp [hzK, hzp, crit_mem_U_p3 (hK ▸ hzK), hzx, hzy]
            · have hzp : memBit z p = false := by
                cases hp : memBit z p with
                | false => rfl
                | true => exact absurd (memBit_of_subsetMask hpK hp) hzK
              simp [hzK, hzp, hzx, hzy]
      rw [heq]; exact topAvoid_union_mem_p3 hF hlen hle hxK hyK hxy

/-! ## Exported Theorem 1: `lem_fiber_h3_of_codim_le_2` -/

/-- Any fiber `F_p` with `p ⊆ K` and `|K \ p| ≤ 2` has `0 ∈ barFamily R F_p`
    and `HeightAtMost (barFamily R F_p) 3`. -/
theorem lem_fiber_h3_of_codim_le_2 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K p : Nat} (hK : K = critMask F t) (hK3 : maskCard K ≥ 3)
    (hpK : subsetMask p K = true) (hcodim : maskCard (sdiffMask K p) ≤ 2) :
    0 ∈ barFamily (sdiffMask (unionAll F) K) (fiberTrace F K p) ∧
    HeightAtMost (barFamily (sdiffMask (unionAll F) K) (fiberTrace F K p)) 3 := by
  let U := unionAll F
  let R := sdiffMask U K
  have hR_mem : R ∈ fiberTrace F K p := r_mem_fiberTrace_of_codim_le_2 hF hlen hle hK hpK hcodim
  have h0_mem : 0 ∈ barFamily R (fiberTrace F K p) := by
    unfold barFamily; rw [List.mem_map]
    refine ⟨R, hR_mem, ?_⟩
    apply mask_ext.mp; intro z
    rw [memBit_sdiffMask, memBit_zero]; cases memBit z R <;> rfl
  refine ⟨h0_mem, ?_⟩
  by_cases hc0 : maskCard (sdiffMask K p) = 0
  · have hD0 : sdiffMask K p = 0 := Classical.byContradiction fun hne => by
      have := maskCard_pos_iff.mpr hne; omega
    have hp_eq : p = K := by
      have := or_sdiffMask_of_subset hpK
      rw [hD0] at this; simpa using this
    rw [hp_eq]
    exact lem_top_fiber_h3 hF hlen hle hK hK3
  · apply bar_height_le_of_height_le
      (fun S hS => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hS)
    intro c hc hch
    exact Classical.byContradiction fun hgt => by
      cases hch with
      | nil => simp at hgt
      | singleton => simp at hgt
      | @cons a1 a2 rest1 h12 hrest1 =>
        cases hrest1 with
        | singleton => simp at hgt
        | @cons _ a3 rest2 h23 hrest2 =>
          cases hrest2 with
          | singleton => simp at hgt
          | @cons _ a4 _ h34 _ =>
            have ha1 := (fiberTrace_mem_iff hpK).mp (hc a1 (by simp))
            have ha2 := (fiberTrace_mem_iff hpK).mp (hc a2 (by simp))
            have ha3 := (fiberTrace_mem_iff hpK).mp (hc a3 (by simp))
            have ha4 := (fiberTrace_mem_iff hpK).mp (hc a4 (by simp))
            have hdisj : (R &&& p) = 0 := by
              apply mask_ext.mp; intro z
              rw [memBit_and, memBit_zero, memBit_sdiffMask]
              cases hzp : memBit z p with
              | false => simp
              | true => simp [memBit_of_subsetMask hpK hzp]
            have hl12 := strict_lift_or_p3 ha1.1 ha2.1 hdisj h12
            have hl23 := strict_lift_or_p3 ha2.1 ha3.1 hdisj h23
            have hl34 := strict_lift_or_p3 ha3.1 ha4.1 hdisj h34
            let X1 := a1 ||| p
            let X4 := a4 ||| p
            have hUF : U ∈ F := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
            have hDsub : subsetMask (sdiffMask K p) K = true := subsetMask_sdiff_left K p
            by_cases hc1 : maskCard (sdiffMask K p) = 1
            · obtain ⟨x, hxD⟩ := bits_ge1_p3 (m := sdiffMask K p) (by omega)
              have hxK : memBit x K = true := memBit_of_subsetMask hDsub hxD
              have hKp_card : maskCard K = maskCard p + maskCard (sdiffMask K p) := by
                have := maskCard_sdiff hpK; omega
              have hp_ge2 : maskCard p ≥ 2 := by omega
              obtain ⟨y, hy_p⟩ := bits_ge1_p3 (m := p) (by omega)
              have hyX1 : memBit y X1 = true := by
                rw [memBit_or, hy_p]; simp
              obtain ⟨J1, hJ1F, hJ1_ji, hJ1_sub, _⟩ := exists_ji_hitting X1 ha1.2 hyX1
              have hxU : memBit x U = true := crit_mem_U_p3 (hK ▸ hxK)
              obtain ⟨J2, _, hJ2_ji, _, hxJ2⟩ := exists_ji_hitting U hUF hxU
              have hJ1_lt_X1 : strictSubsetMask J1 X1 = true := by
                refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, hJ1_sub⟩
                have hcov : ∀ z, memBit z (critMask F t) = true → memBit z J1 = true ∨ memBit z J2 = true := by
                  intro z hz
                  rw [← hK] at hz
                  by_cases hzp : memBit z p = true
                  · left
                    have hzX1 : memBit z X1 = true := by rw [memBit_or, hzp]; simp
                    rwa [← heq] at hzX1
                  · right
                    have hzp_f : memBit z p = false := Bool.eq_false_iff.mpr hzp
                    have hzD : memBit z (sdiffMask K p) = true := by
                      rw [memBit_sdiffMask, hz, hzp_f]; rfl
                    have hDeq : sdiffMask K p = 1 <<< x := by
                      refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun w hw => ?_)
                        (by rw [maskCard_one_shiftLeft, hc1])).symm
                      rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hxD
                    rw [hDeq, memBit_one_shiftLeft] at hzD
                    have : z = x := by simpa using hzD
                    subst this; exact hxJ2
                exact (lem_rho_c_ge_3 hF hlen hle).2 J1 J2 hJ1_ji hJ2_ji hcov
              have hX4_lt_U : strictSubsetMask X4 U = true := by
                refine strictSubsetMask_iff.mpr ⟨fun heq => ?_,
                  or_subsetMask_iff.mpr ⟨subsetMask_trans ha4.1 (subsetMask_sdiff_left U K),
                    subsetMask_iff.mpr fun z hz => crit_mem_U_p3 (hK ▸ memBit_of_subsetMask hpK hz)⟩⟩
                have hxX4 : memBit x X4 = true := by rw [heq]; exact hxU
                rw [memBit_or, Bool.or_eq_true] at hxX4
                rcases hxX4 with hxa | hxp
                · have := memBit_of_subsetMask ha4.1 hxa
                  rw [memBit_sdiffMask, hxK] at this; simp at this
                · rw [memBit_sdiffMask, hxp] at hxD; simp at hxD
              have hch6 : StrictChain [J1, X1, a2 ||| p, a3 ||| p, X4, U] :=
                StrictChain.cons hJ1_lt_X1 (StrictChain.cons hl12 (StrictChain.cons hl23
                  (StrictChain.cons hl34 (StrictChain.cons hX4_lt_U (StrictChain.singleton U)))))
              have hc6 : ∀ z ∈ [J1, X1, a2 ||| p, a3 ||| p, X4, U], z ∈ F := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz; · exact hJ1F
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha1.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha2.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha3.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha4.2
                simp at hz; subst hz; exact hUF
              have := hF.1.2.1 _ hc6 hch6; simp at this
            · have hc2 : maskCard (sdiffMask K p) = 2 := by omega
              obtain ⟨x, y, hxy, hxD, hyD⟩ := bits_ge2_p3 (m := sdiffMask K p) (by omega)
              have hxK : memBit x (critMask F t) = true := hK ▸ memBit_of_subsetMask hDsub hxD
              have hyK : memBit y (critMask F t) = true := hK ▸ memBit_of_subsetMask hDsub hyD
              let Cx := sdiffMask U (1 <<< x)
              have hCxF : Cx ∈ F := coatom_mem_p3 hF hlen hle hxK
              have hX4_lt_Cx : strictSubsetMask X4 Cx = true := by
                refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_iff.mpr fun z hz => ?_⟩
                · have hyCx : memBit y Cx = true := by
                    dsimp only [Cx, U]; rw [memBit_sdiffMask, memBit_one_shiftLeft]
                    simp [crit_mem_U_p3 hyK, hxy.symm]
                  rw [← heq] at hyCx
                  rw [memBit_or, Bool.or_eq_true] at hyCx
                  rcases hyCx with hya | hyp
                  · have := memBit_of_subsetMask ha4.1 hya
                    rw [memBit_sdiffMask, hK, hyK] at this; simp at this
                  · rw [memBit_sdiffMask, hyp] at hyD; simp at hyD
                · rw [memBit_or, Bool.or_eq_true] at hz
                  dsimp only [Cx, U]; rw [memBit_sdiffMask, memBit_one_shiftLeft]
                  rcases hz with hza | hzp
                  · have hzR := memBit_of_subsetMask ha4.1 hza
                    rw [memBit_sdiffMask, Bool.and_eq_true] at hzR
                    have hzx : (z == x) = false := by
                      cases hb : (z == x) with
                      | false => rfl
                      | true =>
                        have : z = x := by simpa using hb
                        subst this; rw [memBit_of_subsetMask hDsub hxD] at hzR; simp at hzR
                    simp [hzR.1, hzx]
                  · have hzK := memBit_of_subsetMask hpK hzp
                    have hzx : (z == x) = false := by
                      cases hb : (z == x) with
                      | false => rfl
                      | true =>
                        have : z = x := by simpa using hb
                        subst this; rw [memBit_sdiffMask, hzp] at hxD; simp at hxD
                    simp [crit_mem_U_p3 (hK ▸ hzK), hzx]
              have hCx_lt_U : strictSubsetMask Cx U = true := by
                refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_sdiff_left U (1 <<< x)⟩
                have hxU : memBit x U = true := crit_mem_U_p3 hxK
                dsimp only [Cx] at heq
                rw [← heq, memBit_sdiffMask, memBit_one_shiftLeft] at hxU; simp at hxU
              have hch6 : StrictChain [a1 ||| p, a2 ||| p, a3 ||| p, X4, Cx, U] :=
                StrictChain.cons hl12 (StrictChain.cons hl23 (StrictChain.cons hl34
                  (StrictChain.cons hX4_lt_Cx (StrictChain.cons hCx_lt_U (StrictChain.singleton U)))))
              have hc6 : ∀ z ∈ [a1 ||| p, a2 ||| p, a3 ||| p, X4, Cx, U], z ∈ F := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha1.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha2.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha3.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact ha4.2
                rcases List.mem_cons.mp hz with rfl | hz; · exact hCxF
                simp at hz; subst hz; exact hUF
              have := hF.1.2.1 _ hc6 hch6; simp at this

/-! ## Exported Theorem 2: `lem_k3_p0_avoid_ub` -/

private theorem avoidSum_singleton_le {F : Family} (hF : MinimalCounterexample 5 F)
    {K : Nat} (hlen1 : (fiberTrace F K 0).length = 1) :
    maskCard (sdiffMask (unionAll F) K) ≥ 2 ∧
    avoidSum (sdiffMask (unionAll F) K) (fiberTrace F K 0) ≤
      maskCard (sdiffMask (unionAll F) K) - 2 := by
  have h0K : subsetMask 0 K = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
  match hL : fiberTrace F K 0 with
  | [] => rw [hL, List.length_nil] at hlen1; omega
  | [X] =>
    have hX := (fiberTrace_mem_iff (A := X) h0K).mp (by rw [hL]; simp)
    have hXsub : subsetMask X (sdiffMask (unionAll F) K) = true := hX.1
    have hXF : X ∈ F := by simpa using hX.2
    have hX2 : 2 ≤ maskCard X := no_singletons hF.1 X hXF
    have hXR : maskCard X ≤ maskCard (sdiffMask (unionAll F) K) := maskCard_le_of_subset hXsub
    have hav : avoidSum (sdiffMask (unionAll F) K) [X] =
        maskCard (sdiffMask (unionAll F) K) - maskCard X := by
      have hcard := maskCard_sdiff hXsub
      unfold avoidSum; simp; omega
    rw [hav]
    exact ⟨by omega, by omega⟩
  | _ :: _ :: _ => rw [hL] at hlen1; simp at hlen1

/-- When `|critMask F t| = 3`, the zero-fiber `F_0` satisfies sharp avoidance bounds
    depending on `z_0 = |F_0|`. -/
theorem lem_k3_p0_avoid_ub {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    (hK3 : maskCard (critMask F t) = 3) :
    let K := critMask F t
    let R := sdiffMask (unionAll F) K
    let z0 := (fiberTrace F K 0).length
    (z0 = 0 → avoidSum R (fiberTrace F K 0) = 0) ∧
    (z0 = 1 → maskCard R ≥ 2 ∧ avoidSum R (fiberTrace F K 0) ≤ maskCard R - 2) ∧
    (z0 ≥ 2 → maskCard R ≥ 3 ∧ unionAll (fiberTrace F K 0) = R ∧ avoidSum R (fiberTrace F K 0) ≤ maskCard R) := by
  intro K R z0
  have h0K : subsetMask 0 K = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
  refine ⟨?_, ?_, ?_⟩
  · intro hz0
    have hem : fiberTrace F K 0 = [] := List.eq_nil_of_length_eq_zero hz0
    rw [hem]; unfold avoidSum; simp
  · intro hz1
    exact avoidSum_singleton_le hF hz1
  · intro hz2
    let F0 := fiberTrace F K 0
    let M0 := unionAll F0
    have hz2' : F0.length ≥ 2 := hz2
    have hF0_ne : F0 ≠ [] := fun hem => by
      rw [hem, List.length_nil] at hz2'; omega
    have hM0_mem : M0 ∈ F0 := unionAll_mem hF0_ne (fiberTrace_unionClosed hF.1.1.2.2.2 K 0)
    obtain ⟨X1, hX1_mem, hX1_ne⟩ := exists_mem_ne_p3 (fiberTrace_nodup hF.1.1.1 K 0) hz2' M0
    have hX1 := (fiberTrace_mem_iff h0K).mp hX1_mem
    have hM0 := (fiberTrace_mem_iff h0K).mp hM0_mem
    have hX1F : X1 ∈ F := by simpa using hX1.2
    have hM0F : M0 ∈ F := by simpa using hM0.2
    have hM0_eq_R : M0 = R := Classical.byContradiction fun hne => by
      have hex_u : ∃ u, memBit u R = true ∧ memBit u M0 = false :=
        Classical.byContradiction fun hnone => hne (subsetMask_antisymm hM0.1 (subsetMask_iff.mpr fun u hu => by
          cases hb : memBit u M0 with
          | true => rfl
          | false => exact False.elim (hnone ⟨u, hu, hb⟩)))
      rcases hex_u with ⟨u, huR, huM0⟩
      have ht9 := lem_min5_t_ge_9 hF hlen
      have hfu_lt : freq F u < F.length := by have := hle u; omega
      let MA := maxAvoid F u
      have hMA_mem : MA ∈ F := maxAvoid_mem hF.1.1.2.2.2 hfu_lt
      have hMA_av : memBit u MA = false := maxAvoid_avoid F u
      have huR' : memBit u (unionAll F) = true ∧ memBit u K = false := by
        rw [memBit_sdiffMask, Bool.and_eq_true] at huR
        exact ⟨huR.1, by simpa using huR.2⟩
      have huU : memBit u (unionAll F) = true := huR'.1
      have huK : memBit u K = false := huR'.2
      have hK_MA : subsetMask K MA = true := by
        rw [subsetMask_iff]; intro w hwK
        have ⟨hwU, hfw⟩ := (memBit_critMask_iff F t w).mp hwK
        have hwu : w ≠ u := fun h => by subst h; rw [hwK] at huK; cases huK
        exact crit_mem_maxAvoid hF hle hlen hwU huU hfw hwu
      have hK_card : maskCard K = 3 := hK3
      obtain ⟨z0b, x, y, hzx, hzy, hxy, hz0K, hxK, hyK⟩ := bits_ge3_p3 (m := K) (by omega)
      have hz0_MA : memBit z0b MA = true := memBit_of_subsetMask hK_MA hz0K
      obtain ⟨J, hJF, hJ_ji, hJ_MA, hz0J⟩ := exists_ji_hitting MA hMA_mem hz0_MA
      have hK_eq_3 : K = ((1 <<< z0b) ||| (1 <<< x) ||| (1 <<< y)) := by
        have hdisj1 : ((1 <<< z0b) &&& (1 <<< x)) = 0 := by
          apply mask_ext.mp; intro w
          rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
          by_cases h : w = z0b <;> simp [h, hzx]
        have hdisj2 : (((1 <<< z0b) ||| (1 <<< x)) &&& (1 <<< y)) = 0 := by
          apply mask_ext.mp; intro w
          rw [memBit_and, memBit_zero, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, memBit_one_shiftLeft]
          by_cases h1 : w = z0b <;> by_cases h2 : w = x <;> simp [h1, h2, hzy, hxy]
        have hcard3 : maskCard ((1 <<< z0b) ||| (1 <<< x) ||| (1 <<< y)) = 3 := by
          rw [maskCard_or_disjoint hdisj2, maskCard_or_disjoint hdisj1,
            maskCard_one_shiftLeft, maskCard_one_shiftLeft, maskCard_one_shiftLeft]
        refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun w hw => ?_) (by omega)).symm
        simp only [memBit_or, memBit_one_shiftLeft, Bool.or_eq_true] at hw
        rcases hw with (h | h) | h
        · have : w = z0b := by simpa using h
          subst this; exact hz0K
        · have : w = x := by simpa using h
          subst this; exact hxK
        · have : w = y := by simpa using h
          subst this; exact hyK
      have hUF : unionAll F ∈ F := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
      have hJ_avoid_xy : memBit x J = false ∧ memBit y J = false := by
        have hnot : ∀ a b, (a = x ∧ b = y ∨ a = y ∧ b = x) → memBit a J = false := by
          intro a b hab
          exact Classical.byContradiction fun ha_true => by
            have haJ : memBit a J = true := by cases h : memBit a J <;> simp_all
            have hbK : memBit b K = true := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hbU : memBit b (unionAll F) = true := crit_mem_U_p3 hbK
            obtain ⟨J', _, hJ'_ji, _, hbJ'⟩ := exists_ji_hitting (unionAll F) hUF hbU
            have hcov : ∀ w, memBit w (critMask F t) = true → memBit w J = true ∨ memBit w J' = true := by
              intro w hw
              change memBit w K = true at hw
              rw [hK_eq_3, memBit_or, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, memBit_one_shiftLeft] at hw
              simp only [Bool.or_eq_true, beq_iff_eq] at hw
              rcases hw with (rfl | rfl) | rfl
              · exact Or.inl hz0J
              · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl haJ
                · exact Or.inr hbJ'
              · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr hbJ'
                · exact Or.inl haJ
            exact (lem_rho_c_ge_3 hF hlen hle).2 J J' hJ_ji hJ'_ji hcov
        exact ⟨hnot x y (Or.inl ⟨rfl, rfl⟩), hnot y x (Or.inr ⟨rfl, rfl⟩)⟩
      let Txy := sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))
      let Cx := sdiffMask (unionAll F) (1 <<< x)
      have hTxyF : Txy ∈ F := topAvoid_union_mem_p3 hF hlen hle hxK hyK hxy
      have hCxF : Cx ∈ F := coatom_mem_p3 hF hlen hle hxK
      have h12 : strictSubsetMask X1 M0 = true :=
        strictSubsetMask_iff.mpr ⟨hX1_ne, subset_unionAll hX1_mem⟩
      have h23 : strictSubsetMask M0 (M0 ||| J) = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_or_left _ _⟩
        have hz0M0 : memBit z0b M0 = false := by
          cases hb : memBit z0b M0 with
          | false => rfl
          | true => have := memBit_of_subsetMask hM0.1 hb; rw [memBit_sdiffMask, hz0K] at this; simp at this
        have hbit := congrArg (memBit z0b) heq
        rw [memBit_or, hz0M0, hz0J] at hbit; cases hbit
      have h34 : strictSubsetMask (M0 ||| J) Txy = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, or_subsetMask_iff.mpr ⟨?_, ?_⟩⟩
        · have huT : memBit u Txy = true := by
            dsimp only [Txy]; rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
            have hux : u ≠ x := fun h => by subst h; rw [hxK] at huK; cases huK
            have huy : u ≠ y := fun h => by subst h; rw [hyK] at huK; cases huK
            simp [huU, hux, huy]
          have huJ : memBit u J = false := by
            cases hb : memBit u J with
            | false => rfl
            | true => rw [memBit_of_subsetMask hJ_MA hb] at hMA_av; cases hMA_av
          rw [← heq, memBit_or, huM0, huJ] at huT; cases huT
        · rw [subsetMask_iff]; intro w hw
          have hwR := memBit_of_subsetMask hM0.1 hw
          rw [memBit_sdiffMask, Bool.and_eq_true] at hwR
          dsimp only [Txy]; rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
          have hwx : w ≠ x := fun h => by subst h; rw [hxK] at hwR; simp at hwR
          have hwy : w ≠ y := fun h => by subst h; rw [hyK] at hwR; simp at hwR
          simp [hwR.1, hwx, hwy]
        · rw [subsetMask_iff]; intro w hw
          have hwU := memBit_of_subsetMask (subset_unionAll hJF) hw
          dsimp only [Txy]; rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
          have hwx : w ≠ x := fun h => by subst h; rw [hJ_avoid_xy.1] at hw; cases hw
          have hwy : w ≠ y := fun h => by subst h; rw [hJ_avoid_xy.2] at hw; cases hw
          simp [hwU, hwx, hwy]
      have h45 : strictSubsetMask Txy Cx = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_iff.mpr fun w hw => ?_⟩
        · have hyCx : memBit y Cx = true := by
            dsimp only [Cx]; rw [memBit_sdiffMask, memBit_one_shiftLeft]
            simp [crit_mem_U_p3 hyK, hxy.symm]
          rw [← heq] at hyCx; dsimp only [Txy] at hyCx
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hyCx; simp at hyCx
        · dsimp only [Txy, Cx] at hw ⊢
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hw
          have hw' := (Bool.and_eq_true _ _).mp hw
          have hwx : (w == x) = false := by cases hb : (w == x) <;> simp_all
          rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp [hw'.1, hwx]
      have h56 : strictSubsetMask Cx (unionAll F) = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_sdiff_left _ _⟩
        have hxU := crit_mem_U_p3 hxK
        dsimp only [Cx] at heq
        rw [← heq, memBit_sdiffMask, memBit_one_shiftLeft] at hxU; simp at hxU
      have hMJ_F : (M0 ||| J) ∈ F := hF.1.1.2.2.2 M0 hM0F J hJF
      have hch6 : StrictChain [X1, M0, M0 ||| J, Txy, Cx, unionAll F] :=
        StrictChain.cons h12 (StrictChain.cons h23 (StrictChain.cons h34
          (StrictChain.cons h45 (StrictChain.cons h56 (StrictChain.singleton (unionAll F))))))
      have hc6 : ∀ z ∈ [X1, M0, M0 ||| J, Txy, Cx, unionAll F], z ∈ F := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz; · exact hX1F
        rcases List.mem_cons.mp hz with rfl | hz; · exact hM0F
        rcases List.mem_cons.mp hz with rfl | hz; · exact hMJ_F
        rcases List.mem_cons.mp hz with rfl | hz; · exact hTxyF
        rcases List.mem_cons.mp hz with rfl | hz; · exact hCxF
        simp at hz; subst hz; exact hUF
      have := hF.1.2.1 _ hc6 hch6; simp at this
    have hX1_card : 2 ≤ maskCard X1 := no_singletons hF.1 X1 hX1F
    have hX1_lt_R : maskCard X1 < maskCard R := by
      rw [← hM0_eq_R]
      exact maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hX1_ne, subset_unionAll hX1_mem⟩)
    have hR3 : maskCard R ≥ 3 := by omega
    have h0_bar : 0 ∈ barFamily R F0 := by
      unfold barFamily; rw [List.mem_map]
      refine ⟨R, hM0_eq_R ▸ hM0_mem, ?_⟩
      apply mask_ext.mp; intro z; rw [memBit_sdiffMask, memBit_zero]; cases memBit z R <;> rfl
    have hK0_card : maskCard (sdiffMask K 0) ≥ 3 := by
      have hsdiff := maskCard_sdiff h0K
      have hK_card : maskCard K = 3 := hK3
      rw [maskCard_zero] at hsdiff; omega
    have hH2 : HeightAtMost (barFamily R F0) 2 := by
      apply bar_height_le_of_height_le
        (fun S hS => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hS)
      exact (lem_full_top_fiber_h2 hF hlen hle (subsetMask_refl K) h0K hK0_card).1
    have hsub_F0 : ∀ S ∈ F0, subsetMask S R = true :=
      fun S hS => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hS
    have hbd := lem_p3_p0_bound (barFamily_nodup (fiberTrace_nodup hF.1.1.1 K 0) hsub_F0)
      h0_bar (barFamily_intersectionClosed (fiberTrace_unionClosed hF.1.1.2.2.2 K 0))
      (fun D hD => barFamily_subset hD) hH2
    rw [← avoidSum_eq_barSum] at hbd
    exact ⟨hR3, hM0_eq_R, hbd⟩

/-! ## Exported Theorem 3: `thm_r_le_23` -/

private def fiberDelta8 (F : Family) (K R : Nat) (p : Nat) : Int :=
  8 * (avoidSum R (fiberTrace F K p) : Int) -
  4 * (maskCard R : Int) * ((fiberTrace F K p).length : Int)

private theorem barSum_zero_le {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hsub : ∀ D ∈ A, subsetMask D R = true) :
    barSum A ≤ maskCard R * (A.length - 1) := by
  induction A with
  | nil => simp at h0
  | cons a t ih =>
    have hnd_t := (List.nodup_cons.mp hnd).2
    have hsub_t : ∀ D ∈ t, subsetMask D R = true := fun D hD => hsub D (by simp [hD])
    by_cases ha0 : a = 0
    · subst ha0
      have hlen_sum : ∀ L : List Nat, (∀ D ∈ L, subsetMask D R = true) → barSum L ≤ maskCard R * L.length := by
        intro L hL
        induction L with
        | nil => unfold barSum; simp
        | cons x xs ihx =>
          have hx := maskCard_le_of_subset (hL x (by simp))
          have hxs := ihx (fun D hD => hL D (by simp [hD]))
          unfold barSum at hxs ⊢
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
      have hbt := hlen_sum t hsub_t
      unfold barSum at hbt ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, maskCard_zero, Nat.zero_add, Nat.add_sub_cancel]
      exact hbt
    · have h0t : 0 ∈ t := by
        rcases List.mem_cons.mp h0 with rfl | h
        · exact absurd rfl ha0
        · exact h
      have ht_pos : t.length ≥ 1 := List.length_pos_of_mem h0t
      have hbt := ih hnd_t h0t hsub_t
      have ha_le : maskCard a ≤ maskCard R := maskCard_le_of_subset (hsub a (by simp))
      unfold barSum at hbt ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
      have hmul : maskCard R * t.length = maskCard R + maskCard R * (t.length - 1) := by
        calc maskCard R * t.length = maskCard R * (1 + (t.length - 1)) := by congr 1; omega
          _ = maskCard R + maskCard R * (t.length - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem sum_range_indicator_int_p3 (N k : Nat) (hk : k < N) (p : Nat → Bool) :
    ((List.range N).map (fun m => if p m && (k == m) then (1 : Int) else 0)).sum =
    if p k then 1 else 0 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    by_cases heq : k = n
    · subst heq
      have hzero : ((List.range k).map (fun m => if p m && (k == m) then (1 : Int) else 0)).sum = 0 := by
        calc ((List.range k).map (fun m => if p m && (k == m) then (1 : Int) else 0)).sum
            = ((List.range k).map (fun _ => (0 : Int))).sum := by
              apply listSum_map_congr; intro m hm
              have hm_lt := List.mem_range.mp hm
              have hne : (k == m) = false := by simp [beq_eq_false_iff_ne]; omega
              simp [hne]
          _ = 0 := listSum_map_zero _
      rw [hzero]; simp
    · have hne : (k == n) = false := by simp [beq_eq_false_iff_ne]; exact heq
      rw [ih (by omega), hne]; simp

private theorem sum_range_filter_mask_int_p3 (L : List Nat) (S N : Nat)
    (hN : ∀ A ∈ L, (A &&& S) < N) (p : Nat → Bool) :
    ((List.range N).map (fun m =>
      if p m then ((L.filter (fun A => (A &&& S) == m)).length : Int) else 0)).sum =
    ((L.filter (fun A => p (A &&& S))).length : Int) := by
  induction L with
  | nil =>
    calc ((List.range N).map (fun m =>
          if p m then ((List.filter (fun A => (A &&& S) == m) []).length : Int) else 0)).sum
        = ((List.range N).map (fun _ => (0 : Int))).sum := by
          apply listSum_map_congr; intro m _; simp
      _ = (([] : List Nat).length : Int) := listSum_map_zero _
  | cons A rest ih =>
    have hN_rest : ∀ X ∈ rest, (X &&& S) < N := fun X hX => hN X (by simp [hX])
    have hA_lt := hN A (by simp)
    have hsplit :
        ((List.range N).map (fun m =>
          if p m then (((A :: rest).filter (fun X => (X &&& S) == m)).length : Int) else 0)).sum =
        ((List.range N).map (fun m => if p m && ((A &&& S) == m) then (1 : Int) else 0)).sum +
        ((List.range N).map (fun m =>
          if p m then ((rest.filter (fun X => (X &&& S) == m)).length : Int) else 0)).sum := by
      rw [listSum_map_add]
      apply listSum_map_congr; intro m _
      simp only [List.filter_cons]
      cases hpm : p m <;> cases hAm : ((A &&& S) == m) <;> simp <;> omega
    rw [hsplit, sum_range_indicator_int_p3 N (A &&& S) hA_lt p, ih hN_rest]
    simp only [List.filter_cons]
    cases p (A &&& S) <;> simp <;> omega

private theorem bal_eq_zero_of_crit_p3 {F : Family} {t S N i : Nat}
    (hlen : F.length = 2 * t) (hfc : freq F i = t)
    (hiS : memBit i S = true) (hN : ∀ A ∈ F, (A &&& S) < N) :
    ((List.range N).map (fun m =>
      let z := ((fiberTrace F S m).length : Int)
      if m.testBit i then z else -z)).sum = 0 := by
  have hsplit :
      ((List.range N).map (fun m =>
        let z := ((fiberTrace F S m).length : Int)
        if m.testBit i then z else -z)).sum =
      ((List.range N).map (fun m =>
        if m.testBit i then ((F.filter (fun A => (A &&& S) == m)).length : Int) else 0)).sum +
      (-1 : Int) * ((List.range N).map (fun m =>
        if !m.testBit i then ((F.filter (fun A => (A &&& S) == m)).length : Int) else 0)).sum := by
    rw [listSum_map_smul, listSum_map_add]
    apply listSum_map_congr; intro m _
    simp only [fiberTrace, List.length_map]
    cases m.testBit i <;> simp <;> omega
  rw [hsplit, sum_range_filter_mask_int_p3 F S N hN (fun m => m.testBit i),
      sum_range_filter_mask_int_p3 F S N hN (fun m => !m.testBit i)]
  have hpos_eq : (F.filter (fun A => (A &&& S).testBit i)).length = freq F i := by
    unfold freq; congr 1; apply List.filter_congr; intro A _
    change memBit i (A &&& S) = memBit i A
    rw [memBit_and, hiS, Bool.and_true]
  have hneg_eq : (F.filter (fun A => !(A &&& S).testBit i)).length = F.length - freq F i := by
    have hsp := length_filter_add_not F (fun A => memBit i A)
    have hcongr : F.filter (fun A => !(A &&& S).testBit i) = F.filter (fun A => !memBit i A) := by
      apply List.filter_congr; intro A _
      change (!memBit i (A &&& S)) = !memBit i A
      rw [memBit_and, hiS, Bool.and_true]
    rw [hcongr]
    unfold freq at hsp ⊢; omega
  rw [hpos_eq, hneg_eq, hfc, hlen, show 2 * t - t = t by omega]
  omega

private theorem p3_h3_fiber_delta8_ub {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K p : Nat} (hK : K = critMask F t) (hK3 : maskCard K ≥ 3)
    (hpK : subsetMask p K = true) (hcodim : maskCard (sdiffMask K p) ≤ 2) :
    2 * fiberDelta8 F K (sdiffMask (unionAll F) K) p ≤
      (maskCard (sdiffMask (unionAll F) K) : Int) * (maskCard (sdiffMask (unionAll F) K) : Int) := by
  let R := sdiffMask (unionAll F) K
  have ⟨h0, hH3⟩ := lem_fiber_h3_of_codim_le_2 hF hlen hle hK hK3 hpK hcodim
  have hsub_ft : ∀ S ∈ fiberTrace F K p, subsetMask S R = true :=
    fun S hS => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hS
  have hbd := lem_p3_n35a_bound (barFamily_nodup (fiberTrace_nodup hF.1.1.1 K p) hsub_ft)
    h0 (barFamily_intersectionClosed (fiberTrace_unionClosed hF.1.1.2.2.2 K p))
    (fun D hD => barFamily_subset hD) hH3
  rw [← avoidSum_eq_barSum, barFamily_length] at hbd
  simp only [Int.ofNat_eq_natCast] at hbd
  dsimp only [fiberDelta8]
  grind

private theorem p3_global_delta8_nonneg {F : Family} (_hF : MinimalCounterexample 5 F)
    {t s : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K : Nat} (hKlt : ∀ A ∈ F, (A &&& K) < (1 <<< s)) :
    0 ≤ ((List.range (1 <<< s)).map (fiberDelta8 F K (sdiffMask (unionAll F) K))).sum := by
  let R := sdiffMask (unionAll F) K
  have hKR : (R &&& K) = 0 := and_sdiffMask_right (unionAll F) K
  have hlb := global_avoid_sum_lb s t hlen hle hKR hKlt
  have hlen_sum :
      ((List.range (1 <<< s)).map (fun p => ((fiberTrace F K p).length : Int))).sum =
      (F.length : Int) := by
    have h1 := sum_range_filter_mask_int_p3 F K (1 <<< s) hKlt (fun _ => true)
    have hflt : F.filter (fun _ => true) = F := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [hflt] at h1
    have hcongr : ((List.range (1 <<< s)).map (fun p => ((fiberTrace F K p).length : Int))).sum =
        ((List.range (1 <<< s)).map (fun m =>
          if (fun _ => true) m then ((F.filter (fun A => (A &&& K) == m)).length : Int) else 0)).sum := by
      apply listSum_map_congr; intro m _
      simp [fiberTrace]
    rw [hcongr, h1]
  have hsum_nat : ∀ L : List Nat, ∀ f : Nat → Nat,
      ((L.map f).sum : Int) = (L.map (fun x => (f x : Int))).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons a rest ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]
  have hsplit :
      ((List.range (1 <<< s)).map (fiberDelta8 F K R)).sum =
      8 * (((List.range (1 <<< s)).map (fun p => avoidSum R (fiberTrace F K p))).sum : Int) -
      4 * (maskCard R : Int) *
        ((List.range (1 <<< s)).map (fun p => ((fiberTrace F K p).length : Int))).sum := by
    have hs1 := (listSum_map_smul (8 : Int) (List.range (1 <<< s)) (fun p => (avoidSum R (fiberTrace F K p) : Int))).symm
    have hs2 := (listSum_map_smul (-(4 * (maskCard R : Int))) (List.range (1 <<< s))
      (fun p => ((fiberTrace F K p).length : Int))).symm
    calc ((List.range (1 <<< s)).map (fiberDelta8 F K R)).sum
        = ((List.range (1 <<< s)).map (fun p =>
            8 * (avoidSum R (fiberTrace F K p) : Int) +
            (-(4 * (maskCard R : Int)) * ((fiberTrace F K p).length : Int)))).sum := by
          apply listSum_map_congr; intro p _; dsimp only [fiberDelta8]; grind
      _ = ((List.range (1 <<< s)).map (fun p => 8 * (avoidSum R (fiberTrace F K p) : Int))).sum +
          ((List.range (1 <<< s)).map (fun p => -(4 * (maskCard R : Int)) * ((fiberTrace F K p).length : Int))).sum := by
          rw [listSum_map_add]
      _ = 8 * (((List.range (1 <<< s)).map (fun p => avoidSum R (fiberTrace F K p))).sum : Int) -
          4 * (maskCard R : Int) * ((List.range (1 <<< s)).map (fun p => ((fiberTrace F K p).length : Int))).sum := by
          rw [hs1, hs2, hsum_nat]; grind
  rw [hsplit, hlen_sum, hlen]
  have hlb_int : (maskCard R : Int) * (t : Int) ≤
      (((List.range (1 <<< s)).map (fun p => avoidSum R (fiberTrace F K p))).sum : Int) := by
    simpa [Int.natCast_mul] using Int.ofNat_le.mpr hlb
  have h2t_int : ((2 * t : Nat) : Int) = 2 * (t : Int) := by omega
  rw [h2t_int]
  have := Int.mul_le_mul_of_nonneg_left hlb_int (by decide : (0 : Int) ≤ 8)
  grind

private theorem p3_relabel_crit {F : Family} (hF : MinimalCounterexample 5 F)
    {t s : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    (hKs : maskCard (critMask F t) = s) (hs : s = 3 ∨ s = 4) :
    let K := critMask F t
    let Slist := maskElems K
    let rest := (maskElems (unionAll F)).filter (fun x => !Slist.contains x)
    let coords := Slist ++ rest
    let F' := relabelFamily coords F
    MinimalCounterexample 5 F' ∧ F'.length = 2 * t ∧ (∀ i, freq F' i ≤ t) ∧
    critMask F' t = (1 <<< s) - 1 ∧
    maskCard (sdiffMask (unionAll F') (critMask F' t)) = maskCard (sdiffMask (unionAll F) K) := by
  intro K Slist rest coords F'
  have hnd_S : Slist.Nodup := maskElems_nodup K
  have hnd_rest : rest.Nodup := (maskElems_nodup (unionAll F)).filter _
  have hnd_c : coords.Nodup := nodup_append_of_disjoint_p3 hnd_S hnd_rest fun x hx hmem => by
    have h1 := (List.mem_filter.mp hmem).2
    have h2 : Slist.contains x = true := List.contains_iff_mem.mpr hx
    rw [h2] at h1; simp at h1
  have hcov : ∀ x, memBit x (unionAll F) = true ↔ x ∈ coords := by
    intro x
    constructor
    · intro hxU
      have hxm : x ∈ maskElems (unionAll F) := mem_maskElems.mpr hxU
      by_cases hmem : x ∈ Slist
      · exact List.mem_append_left rest hmem
      · have hnot : !Slist.contains x = true := by
          cases hb : Slist.contains x with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hb) hmem
        exact List.mem_append_right Slist (List.mem_filter.mpr ⟨hxm, hnot⟩)
    · intro hxc
      rcases List.mem_append.mp hxc with hxs | hxr
      · exact crit_mem_U_p3 (mem_maskElems.mp hxs)
      · exact mem_maskElems.mp (List.mem_filter.mp hxr).1
  obtain ⟨hmin', hlen', hle', _, hcard', _, hcrit_lt, hcrit_ge⟩ :=
    relabel_minimalCounterexample hF hlen hle hnd_c hcov
  have hcard_U_coords : maskCard (unionAll F) = coords.length := by
    have h1 := nodup_length_eq_of_iff (maskElems_nodup (unionAll F)) hnd_c
      (fun x => by rw [mem_maskElems, hcov x])
    simpa [maskCard] using h1
  have hcard_U' : maskCard (unionAll F') = maskCard (unionAll F) := by
    rw [show F' = relabelFamily coords F from rfl, hcard', hcard_U_coords]
  have hSlen : Slist.length = s := hKs
  have hK'_eq : critMask F' t = (1 <<< s) - 1 := by
    apply mask_ext.mp; intro j
    by_cases hjs : j < s
    · have hjc : j < coords.length := by dsimp [coords]; rw [List.length_append, hSlen]; omega
      have hget : coords.getD j 0 ∈ Slist := by
        have hlt_S : j < Slist.length := by omega
        dsimp [coords]
        rw [getD_append_left_p3 0 hlt_S]
        exact getD_mem_of_lt_p3 0 hlt_S
      have h1 : memBit j (critMask F' t) = true := by
        rw [hcrit_lt j hjc]; exact mem_maskElems.mp hget
      have h2 : memBit j ((1 <<< s) - 1) = true := by
        rcases hs with rfl | rfl
        · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
      rw [h1, h2]
    · have h2 : memBit j ((1 <<< s) - 1) = false := by
        by_cases hj16 : j < 16
        · rcases hs with rfl | rfl
          · have : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
                j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
                j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · exact testBit_false_of_ge (by rcases hs with rfl | rfl <;> omega)
      have h1 : memBit j (critMask F' t) = false := by
        by_cases hjc : j < coords.length
        · rw [hcrit_lt j hjc]
          have hlt_rest : j - Slist.length < rest.length := by
            dsimp [coords] at hjc; rw [List.length_append] at hjc; omega
          have hge_S : Slist.length ≤ j := by omega
          have hget_c : coords.getD j 0 = rest.getD (j - Slist.length) 0 := by
            dsimp [coords]; exact getD_append_right_p3 0 hge_S
          rw [hget_c]
          have hmem_r : rest.getD (j - Slist.length) 0 ∈ rest := getD_mem_of_lt_p3 0 hlt_rest
          have hnot_s := (List.mem_filter.mp hmem_r).2
          cases hb : memBit (rest.getD (j - Slist.length) 0) K with
          | false => rfl
          | true =>
            have hmem_s : rest.getD (j - Slist.length) 0 ∈ Slist := mem_maskElems.mpr hb
            have hcon : Slist.contains (rest.getD (j - Slist.length) 0) = true :=
              List.contains_iff_mem.mpr hmem_s
            rw [hcon] at hnot_s; simp at hnot_s
        · exact hcrit_ge j (by omega)
      rw [h1, h2]
  have hKU : subsetMask K (unionAll F) = true := subsetMask_iff.mpr fun z hz => crit_mem_U_p3 hz
  have hK'U' : subsetMask (critMask F' t) (unionAll F') = true :=
    subsetMask_iff.mpr fun z hz => crit_mem_U_p3 hz
  have hcard_K' : maskCard (critMask F' t) = s := by
    rw [hK'_eq]; rcases hs with rfl | rfl <;> decide
  have hcard_K : maskCard K = s := hKs
  have hsdiff1 := maskCard_sdiff hK'U'
  have hsdiff2 := maskCard_sdiff hKU
  exact ⟨hmin', hlen', hle', hK'_eq, by omega⟩

private theorem sum_filter_pos_eq {L : List Nat} {p : Nat → Bool} {f : Nat → Int}
    (hzero : ∀ x ∈ L, p x = false → f x = 0) :
    (L.map f).sum = ((L.filter p).map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun x hx => hzero x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    cases hp : p a with
    | false =>
      have ha0 := hzero a (by simp) hp
      rw [List.filter_cons, hp, ha0]
      simp [ih']
    | true =>
      rw [List.filter_cons, hp]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      omega

private theorem list_sum_map_sub_one (L : List Nat) (z : Nat → Int) :
    (L.map (fun p => z p - 1)).sum = (L.map z).sum - (L.length : Int) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem k4_wt1_delta8_sum_le {F : Family} {R : Nat} {z : Nat → Int}
    (hz_eq : ∀ p, z p = ((fiberTrace F 15 p).length : Int))
    (hbd : ∀ p ∈ [1, 2, 4, 8], (fiberTrace F 15 p).length > 0 →
      fiberDelta8 F 15 R p ≤
      4 * (maskCard R : Int) * z p - 8 * (z p - 1) * (z p - 1))
    (hW4 : ([1, 2, 4, 8].map z).sum ≥ 4) :
    let W1 := ([1, 2, 4, 8].map z).sum
    ([1, 2, 4, 8].map (fiberDelta8 F 15 R)).sum ≤
      4 * (maskCard R : Int) * W1 - 2 * (W1 - 4) * (W1 - 4) := by
  intro W1
  let wt1 := [1, 2, 4, 8]
  let g : Nat → Bool := fun p => decide ((fiberTrace F 15 p).length > 0)
  let active := wt1.filter g
  have hzero_d : ∀ p ∈ wt1, g p = false → fiberDelta8 F 15 R p = 0 := by
    intro p _ hp
    have hlen0 : (fiberTrace F 15 p).length = 0 := by
      dsimp only [g] at hp; simp only [decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at hp; exact hp
    have hem : fiberTrace F 15 p = [] := List.eq_nil_of_length_eq_zero hlen0
    dsimp only [fiberDelta8]; rw [hem]; unfold avoidSum; simp
  have hzero_z : ∀ p ∈ wt1, g p = false → z p = 0 := by
    intro p _ hp
    have hlen0 : (fiberTrace F 15 p).length = 0 := by
      dsimp only [g] at hp; simp only [decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero] at hp; exact hp
    rw [hz_eq p, hlen0]; simp
  have hsum_d : (wt1.map (fiberDelta8 F 15 R)).sum = (active.map (fiberDelta8 F 15 R)).sum :=
    sum_filter_pos_eq hzero_d
  have hsum_z : W1 = (active.map z).sum := sum_filter_pos_eq hzero_z
  have hact_le_nat : active.length ≤ 4 := by
    calc active.length ≤ wt1.length := List.length_filter_le g wt1
      _ = 4 := rfl
  have hk_le4 : (active.length : Int) ≤ 4 := by omega
  have hk_ge1 : (1 : Int) ≤ (active.length : Int) := by
    by_cases hem : active = []
    · rw [hem, List.map_nil, List.sum_nil] at hsum_z; omega
    · have := List.length_pos_iff.mpr hem; omega
  have hitem : ∀ L : List Nat, (∀ p ∈ L, p ∈ wt1 ∧ g p = true) →
      (L.map (fiberDelta8 F 15 R)).sum ≤
      4 * (maskCard R : Int) * (L.map z).sum - 8 * (L.map (fun p => (z p - 1) * (z p - 1))).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      have ha := hL a (by simp)
      have ha_pos : (fiberTrace F 15 a).length > 0 := by
        dsimp only [g] at ha; simpa using ha.2
      have hba := hbd a ha.1 ha_pos
      have ih' := ih (fun x hx => hL x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons]
      grind
  have hact_bd := hitem active (fun p hp => by
    have := List.mem_filter.mp hp; exact ⟨this.1, this.2⟩)
  rw [← hsum_z] at hact_bd
  let k : Int := (active.length : Int)
  let S_sq : Int := (active.map (fun p => (z p - 1) * (z p - 1))).sum
  have hcs := cauchy_schwarz_list_int (active.map (fun p => z p - 1))
  have hcs_sum : (active.map (fun p => z p - 1)).sum = W1 - k := by
    rw [list_sum_map_sub_one, ← hsum_z]
  have hcs_sq : ((active.map (fun p => z p - 1)).map (fun x => x * x)).sum = S_sq := by
    rw [List.map_map]; rfl
  have hcs_len : ((active.map (fun p => z p - 1)).length : Int) = k := by
    rw [List.length_map]
  rw [hcs_sum, hcs_sq, hcs_len] at hcs
  have hstep := k4_wt1_cauchy_step k W1 hk_ge1 hk_le4 hW4
  have hkmul : k * (W1 - 4) * (W1 - 4) ≤ 4 * k * S_sq := by
    have h4cs := Int.mul_le_mul_of_nonneg_left hcs (by decide : (0 : Int) ≤ 4)
    grind
  have hdivk : (W1 - 4) * (W1 - 4) ≤ 4 * S_sq := by
    apply Classical.byContradiction; intro hlt
    have hneg1 : 4 * S_sq - (W1 - 4) * (W1 - 4) ≤ -1 := by omega
    have hneg2 := Int.mul_le_mul_of_nonneg_left hneg1 (by omega : k ≥ 0)
    grind
  rw [hsum_d]
  have h2div := Int.mul_le_mul_of_nonneg_left hdivk (by decide : (0 : Int) ≤ 2)
  grind

private def coeff4 (m : Nat) : Int :=
  (if m.testBit 0 then 1 else -1) +
  (if m.testBit 1 then 1 else -1) +
  (if m.testBit 2 then 1 else -1) +
  (if m.testBit 3 then 1 else -1)

private theorem k4_bal_sum_identity (z : Nat → Int) :
    ((List.range 16).map (fun m => if m.testBit 0 then z m else -z m)).sum +
    ((List.range 16).map (fun m => if m.testBit 1 then z m else -z m)).sum +
    ((List.range 16).map (fun m => if m.testBit 2 then z m else -z m)).sum +
    ((List.range 16).map (fun m => if m.testBit 3 then z m else -z m)).sum =
    4 * z 15 + 2 * (z 7 + z 11 + z 13 + z 14) - 2 * (z 1 + z 2 + z 4 + z 8) - 4 * z 0 := by
  have hcomb :
      ((List.range 16).map (fun m => if m.testBit 0 then z m else -z m)).sum +
      ((List.range 16).map (fun m => if m.testBit 1 then z m else -z m)).sum +
      ((List.range 16).map (fun m => if m.testBit 2 then z m else -z m)).sum +
      ((List.range 16).map (fun m => if m.testBit 3 then z m else -z m)).sum =
      ((List.range 16).map (fun m => coeff4 m * z m)).sum := by
    repeat rw [listSum_map_add]
    apply listSum_map_congr
    intro m _
    unfold coeff4
    cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;> cases m.testBit 3 <;> grind
  rw [hcomb]
  have hr : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show coeff4 0 = -4 by decide, show coeff4 1 = -2 by decide, show coeff4 2 = -2 by decide,
    show coeff4 3 = 0 by decide, show coeff4 4 = -2 by decide, show coeff4 5 = 0 by decide,
    show coeff4 6 = 0 by decide, show coeff4 7 = 2 by decide, show coeff4 8 = -2 by decide,
    show coeff4 9 = 0 by decide, show coeff4 10 = 0 by decide, show coeff4 11 = 2 by decide,
    show coeff4 12 = 0 by decide, show coeff4 13 = 2 by decide, show coeff4 14 = 2 by decide,
    show coeff4 15 = 4 by decide]
  grind

private theorem p3_top_fiber_delta8 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K : Nat} (hK : K = critMask F t) (hK3 : maskCard K ≥ 3)
    (hr1 : maskCard (sdiffMask (unionAll F) K) ≥ 1) :
    let R := sdiffMask (unionAll F) K
    let A := barFamily R (fiberTrace F K K)
    let a := (icAtoms A).length
    let b := (icRank2 A).length
    let S : Int := ((barSum A - maskCard R : Nat) : Int)
    1 ≤ a ∧ a ≤ maskCard R ∧ maskCard R - a ≤ b ∧
    b ≤ a * (a - 1) / 2 + (maskCard R - a) ∧
    S ≥ 0 ∧ (b = 0 → S = 0) ∧ S ≤ ((a * b : Nat) : Int) ∧
    (2 * S - (b : Int)) * (2 * S - (b : Int)) ≤
      ((b * b + 4 * a * (a - 1) * b : Nat) : Int) ∧
    fiberDelta8 F K R K =
      8 * ((maskCard R : Int) + S) - 4 * (maskCard R : Int) * (1 + (a : Int) + (b : Int)) := by
  intro R A a b S
  have hsub_ft : ∀ X ∈ fiberTrace F K K, subsetMask X R = true :=
    fun X hX => fiberTrace_subset_R rfl (fun Y hY => subset_unionAll hY) hX
  have hnd := barFamily_nodup (fiberTrace_nodup hF.1.1.1 K K) hsub_ft
  have hic := barFamily_intersectionClosed (R := R) (fiberTrace_unionClosed hF.1.1.2.2.2 K K)
  have hH3 := lem_top_fiber_h3 hF hlen hle hK hK3
  have hcbar := lem_maxAvoid_cbar_top hF hlen hle (by rw [← hK]; exact subsetMask_refl K)
  have hprop := prop_p3_n35b (fun u => sdiffMask R (sdiffMask (maxAvoid F u) K))
    hr1 hnd hcbar.1 hic (fun D hD => barFamily_subset hD) hH3
    hcbar.2.1 hcbar.2.2.1 hcbar.2.2.2.1 hcbar.2.2.2.2
  dsimp only at hprop
  rcases hprop with ⟨ha1, har, hAlen, hblo, hbhi, hbar, hb0, hSab, hquad, _⟩
  refine ⟨ha1, har, hblo, hbhi, Int.natCast_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro hb; dsimp only [S]; rw [hb0 hb]; rfl
  · have := Int.ofNat_le.mpr hSab
    simpa [S, Int.ofNat_eq_natCast] using this
  · simpa [S, Int.ofNat_eq_natCast] using hquad
  · dsimp only [fiberDelta8]
    rw [avoidSum_eq_barSum]
    change 8 * (barSum A : Int) - 4 * (maskCard R : Int) * ((fiberTrace F K K).length : Int) = _
    rw [← barFamily_length R (fiberTrace F K K)]
    change 8 * (barSum A : Int) - 4 * (maskCard R : Int) * (A.length : Int) = _
    rw [hbar, hAlen]
    simp only [Int.natCast_add]
    dsimp only [S]
    grind

/-- Theorem 5.4 (Pillar 3): Any height-5 minimal counterexample satisfies
    `r = |U \ K| ≤ 23`. -/
theorem thm_r_le_23 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t) :
    maskCard (sdiffMask (unionAll F) (critMask F t)) ≤ 23 := by
  exact Classical.byContradiction fun hgt => by
    have hr24 : maskCard (sdiffMask (unionAll F) (critMask F t)) ≥ 24 := by omega
    rcases thm_k_eq_3_or_4 hF hlen hle with hK3 | hK4
    · -- Case |K| = 3
      let K := critMask F t
      let Slist := maskElems K
      let rest := (maskElems (unionAll F)).filter (fun x => !Slist.contains x)
      let F' := relabelFamily (Slist ++ rest) F
      obtain ⟨hF', hlen', hle', hK'eq, hR_eq⟩ := p3_relabel_crit hF hlen hle hK3 (Or.inl rfl)
      change MinimalCounterexample 5 F' at hF'
      change F'.length = 2 * t at hlen'
      change ∀ i, freq F' i ≤ t at hle'
      change critMask F' t = 7 at hK'eq
      change maskCard (sdiffMask (unionAll F') (critMask F' t)) = maskCard (sdiffMask (unionAll F) K) at hR_eq
      have hK'3 : maskCard (critMask F' t) = 3 := by rw [hK'eq]; decide
      let R' := sdiffMask (unionAll F') 7
      have hr' : maskCard R' ≥ 24 := by
        dsimp only [R']; rw [← hK'eq, hR_eq]; exact hr24
      have hA_lt8 : ∀ A ∈ F', (A &&& (7 : Nat)) < (1 <<< 3) := fun A _ =>
        Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hglob : 0 ≤ ((List.range (1 <<< 3)).map (fiberDelta8 F' 7 R')).sum :=
        p3_global_delta8_nonneg hF' hlen' hle' hA_lt8
      have hsum8 :
          ((List.range (1 <<< 3)).map (fiberDelta8 F' 7 R')).sum =
          fiberDelta8 F' 7 R' 0 +
          (fiberDelta8 F' 7 R' 1 + fiberDelta8 F' 7 R' 2 + fiberDelta8 F' 7 R' 3 +
           fiberDelta8 F' 7 R' 4 + fiberDelta8 F' 7 R' 5 + fiberDelta8 F' 7 R' 6) +
          fiberDelta8 F' 7 R' 7 := by
        have hr8 : List.range (1 <<< 3) = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
        rw [hr8]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      have hmid_each : ∀ p ∈ [1, 2, 3, 4, 5, 6],
          2 * fiberDelta8 F' 7 R' p ≤ (maskCard R' : Int) * (maskCard R' : Int) := by
        intro p hp
        have hp_sub : subsetMask p 7 = true := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        have hp_codim : maskCard (sdiffMask 7 p) ≤ 2 := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        exact p3_h3_fiber_delta8_ub hF' hlen' hle' hK'eq.symm (by decide) hp_sub hp_codim
      have hmid :
          fiberDelta8 F' 7 R' 1 + fiberDelta8 F' 7 R' 2 + fiberDelta8 F' 7 R' 3 +
          fiberDelta8 F' 7 R' 4 + fiberDelta8 F' 7 R' 5 + fiberDelta8 F' 7 R' 6 ≤
          3 * (maskCard R' : Int) * (maskCard R' : Int) := by
        have h1 := hmid_each 1 (by simp)
        have h2 := hmid_each 2 (by simp)
        have h3 := hmid_each 3 (by simp)
        have h4 := hmid_each 4 (by simp)
        have h5 := hmid_each 5 (by simp)
        have h6 := hmid_each 6 (by simp)
        grind
      have hp0_lem := lem_k3_p0_avoid_ub hF' hlen' hle' hK'3
      rw [hK'eq] at hp0_lem
      have hp0 : fiberDelta8 F' 7 R' 0 ≤ 4 * (maskCard R' : Int) - 16 := by
        dsimp only [fiberDelta8]
        by_cases hz0 : (fiberTrace F' 7 0).length = 0
        · rw [hp0_lem.1 hz0, hz0]; simp; omega
        · by_cases hz1 : (fiberTrace F' 7 0).length = 1
          · obtain ⟨_, hav1⟩ := hp0_lem.2.1 hz1
            change avoidSum R' (fiberTrace F' 7 0) ≤ maskCard R' - 2 at hav1
            rw [hz1]
            have h1 : (avoidSum R' (fiberTrace F' 7 0) : Int) ≤ ((maskCard R' - 2 : Nat) : Int) :=
              Int.ofNat_le.mpr hav1
            have hsub : ((maskCard R' - 2 : Nat) : Int) = (maskCard R' : Int) - 2 := by omega
            rw [hsub] at h1
            simp; omega
          · have hz2 : (fiberTrace F' 7 0).length ≥ 2 := by omega
            obtain ⟨_, _, hav2⟩ := hp0_lem.2.2 hz2
            change avoidSum R' (fiberTrace F' 7 0) ≤ maskCard R' at hav2
            have h1 : (avoidSum R' (fiberTrace F' 7 0) : Int) ≤ (maskCard R' : Int) :=
              Int.ofNat_le.mpr hav2
            have hmul : 4 * (maskCard R' : Int) * 2 ≤
                4 * (maskCard R' : Int) * ((fiberTrace F' 7 0).length : Int) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
      have htop := p3_top_fiber_delta8 hF' hlen' hle' hK'eq.symm (by decide) (by dsimp only [R'] at hr'; omega)
      dsimp only at htop
      rcases htop with ⟨ha1, har, hblo, hbhi, hS_nn, hb0, hSab, hquad, htop_eq⟩
      change fiberDelta8 F' 7 R' 7 = _ at htop_eq
      rw [hsum8, htop_eq] at hglob
      have htot : 3 * (maskCard R' : Int) * (maskCard R' : Int) + 4 * (maskCard R' : Int) - 16 +
          (8 * ((maskCard R' : Int) + ((barSum (barFamily R' (fiberTrace F' 7 7)) - maskCard R' : Nat) : Int)) -
           4 * (maskCard R' : Int) *
             (1 + ((icAtoms (barFamily R' (fiberTrace F' 7 7))).length : Int) +
              ((icRank2 (barFamily R' (fiberTrace F' 7 7))).length : Int))) ≥ 0 := by
        grind
      exact thm_pillar3_r_ge_24_extinction (maskCard R')
        (icAtoms (barFamily R' (fiberTrace F' 7 7))).length
        (icRank2 (barFamily R' (fiberTrace F' 7 7))).length
        ((barSum (barFamily R' (fiberTrace F' 7 7)) - maskCard R' : Nat) : Int)
        hr' ha1 har hblo (fun _ => hbhi) hS_nn hb0 hSab hquad htot
    · -- Case |K| = 4
      let K := critMask F t
      let Slist := maskElems K
      let rest := (maskElems (unionAll F)).filter (fun x => !Slist.contains x)
      let F' := relabelFamily (Slist ++ rest) F
      obtain ⟨hF', hlen', hle', hK'eq, hR_eq⟩ := p3_relabel_crit hF hlen hle hK4 (Or.inr rfl)
      change MinimalCounterexample 5 F' at hF'
      change F'.length = 2 * t at hlen'
      change ∀ i, freq F' i ≤ t at hle'
      change critMask F' t = 15 at hK'eq
      change maskCard (sdiffMask (unionAll F') (critMask F' t)) = maskCard (sdiffMask (unionAll F) K) at hR_eq
      let R' := sdiffMask (unionAll F') 15
      have hr' : maskCard R' ≥ 24 := by
        dsimp only [R']; rw [← hK'eq, hR_eq]; exact hr24
      have hA_lt16 : ∀ A ∈ F', (A &&& (15 : Nat)) < (1 <<< 4) := fun A _ =>
        Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hglob : 0 ≤ ((List.range (1 <<< 4)).map (fiberDelta8 F' 15 R')).sum :=
        p3_global_delta8_nonneg hF' hlen' hle' hA_lt16
      have hsum16 :
          ((List.range (1 <<< 4)).map (fiberDelta8 F' 15 R')).sum =
          fiberDelta8 F' 15 R' 0 +
          ([1, 2, 4, 8].map (fiberDelta8 F' 15 R')).sum +
          (fiberDelta8 F' 15 R' 3 + fiberDelta8 F' 15 R' 5 + fiberDelta8 F' 15 R' 6 +
           fiberDelta8 F' 15 R' 9 + fiberDelta8 F' 15 R' 10 + fiberDelta8 F' 15 R' 12) +
          (fiberDelta8 F' 15 R' 7 + fiberDelta8 F' 15 R' 11 +
           fiberDelta8 F' 15 R' 13 + fiberDelta8 F' 15 R' 14) +
          fiberDelta8 F' 15 R' 15 := by
        have hr16 : List.range (1 <<< 4) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
        rw [hr16]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      have hwt2_each : ∀ p ∈ [3, 5, 6, 9, 10, 12],
          2 * fiberDelta8 F' 15 R' p ≤ (maskCard R' : Int) * (maskCard R' : Int) := by
        intro p hp
        have hp_sub : subsetMask p 15 = true := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        have hp_codim : maskCard (sdiffMask 15 p) ≤ 2 := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        exact p3_h3_fiber_delta8_ub hF' hlen' hle' hK'eq.symm (by decide) hp_sub hp_codim
      have hwt2 :
          fiberDelta8 F' 15 R' 3 + fiberDelta8 F' 15 R' 5 + fiberDelta8 F' 15 R' 6 +
          fiberDelta8 F' 15 R' 9 + fiberDelta8 F' 15 R' 10 + fiberDelta8 F' 15 R' 12 ≤
          3 * (maskCard R' : Int) * (maskCard R' : Int) := by
        have h1 := hwt2_each 3 (by simp)
        have h2 := hwt2_each 5 (by simp)
        have h3 := hwt2_each 6 (by simp)
        have h4 := hwt2_each 9 (by simp)
        have h5 := hwt2_each 10 (by simp)
        have h6 := hwt2_each 12 (by simp)
        grind
      have hz0_le1 : (fiberTrace F' 15 0).length ≤ 1 := by
        have h := lem_p2_n15d hF' hlen' hle' (by rw [hK'eq]; decide)
        rwa [hK'eq] at h
      have hp0 : fiberDelta8 F' 15 R' 0 ≤ 4 * (maskCard R' : Int) - 16 := by
        dsimp only [fiberDelta8]
        by_cases hz0 : (fiberTrace F' 15 0).length = 0
        · have hem : fiberTrace F' 15 0 = [] := List.eq_nil_of_length_eq_zero hz0
          rw [hem]; unfold avoidSum; simp; omega
        · have hz1 : (fiberTrace F' 15 0).length = 1 := by omega
          have ⟨_, hav1⟩ := avoidSum_singleton_le hF' (K := 15) hz1
          change avoidSum R' (fiberTrace F' 15 0) ≤ maskCard R' - 2 at hav1
          rw [hz1]
          have h1 : (avoidSum R' (fiberTrace F' 15 0) : Int) ≤ ((maskCard R' - 2 : Nat) : Int) :=
            Int.ofNat_le.mpr hav1
          have hsub : ((maskCard R' - 2 : Nat) : Int) = (maskCard R' : Int) - 2 := by omega
          rw [hsub] at h1
          simp; omega
      have hwt3_each : ∀ p ∈ [7, 11, 13, 14],
          (fiberTrace F' 15 p).length ≥ 1 ∧
          fiberDelta8 F' 15 R' p ≤
            4 * (maskCard R' : Int) * ((fiberTrace F' 15 p).length : Int) - 8 * (maskCard R' : Int) := by
        intro p hp
        have hp_sub : subsetMask p 15 = true := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        have hp_codim : maskCard (sdiffMask 15 p) ≤ 2 := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        have h0 := (lem_fiber_h3_of_codim_le_2 hF' hlen' hle' hK'eq.symm
          (by decide) hp_sub hp_codim).1
        change 0 ∈ barFamily R' (fiberTrace F' 15 p) at h0
        have hsub_ft : ∀ S ∈ fiberTrace F' 15 p, subsetMask S R' = true :=
          fun S hS => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hS
        have hndA := barFamily_nodup (fiberTrace_nodup hF'.1.1.1 15 p) hsub_ft
        have hlenA : (barFamily R' (fiberTrace F' 15 p)).length ≥ 1 := List.length_pos_of_mem h0
        have hlenF : (fiberTrace F' 15 p).length ≥ 1 := by
          rwa [barFamily_length] at hlenA
        have hbs := barSum_zero_le hndA h0 (fun D hD => barFamily_subset hD)
        rw [← avoidSum_eq_barSum, barFamily_length] at hbs
        have hbs_int : (avoidSum R' (fiberTrace F' 15 p) : Int) ≤
            (maskCard R' : Int) * (((fiberTrace F' 15 p).length : Int) - 1) := by
          have h1 := Int.ofNat_le.mpr hbs
          simp only [Int.natCast_mul] at h1
          have hsub1 : (((fiberTrace F' 15 p).length - 1 : Nat) : Int) =
              ((fiberTrace F' 15 p).length : Int) - 1 := by omega
          rw [hsub1] at h1
          exact h1
        refine ⟨hlenF, ?_⟩
        dsimp only [fiberDelta8]
        have := Int.mul_le_mul_of_nonneg_left hbs_int (by decide : (0 : Int) ≤ 8)
        grind
      let z : Nat → Int := fun p => ((fiberTrace F' 15 p).length : Int)
      let W3 : Int := z 7 + z 11 + z 13 + z 14
      let W1 : Int := z 1 + z 2 + z 4 + z 8
      have hbal_i : ∀ i, i < 4 →
          ((List.range 16).map (fun m => if m.testBit i then z m else -z m)).sum = 0 := by
        intro i hi
        have hi15 : memBit i 15 = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide
        have hfc : freq F' i = t := ((memBit_critMask_iff F' t i).mp (hK'eq.symm ▸ hi15)).2
        exact bal_eq_zero_of_crit_p3 hlen' hfc hi15 hA_lt16
      have hbal_eq : 4 * z 15 + 2 * W3 - 2 * W1 - 4 * z 0 = 0 := by
        have hid := k4_bal_sum_identity z
        rw [hbal_i 0 (by decide), hbal_i 1 (by decide), hbal_i 2 (by decide), hbal_i 3 (by decide)] at hid
        dsimp only [W3, W1]; omega
      have htop := p3_top_fiber_delta8 hF' hlen' hle' hK'eq.symm (by decide) (by dsimp only [R'] at hr'; omega)
      dsimp only at htop
      rcases htop with ⟨ha1, har, hblo, hbhi, hS_nn, hb0, hSab, hquad, htop_eq⟩
      change fiberDelta8 F' 15 R' 15 = _ at htop_eq
      let A15 := barFamily R' (fiberTrace F' 15 15)
      let a := (icAtoms A15).length
      let b := (icRank2 A15).length
      have hz15_eq : z 15 = 1 + (a : Int) + (b : Int) := by
        dsimp only [z]
        have hsub_ft : ∀ X ∈ fiberTrace F' 15 15, subsetMask X R' = true :=
          fun X hX => fiberTrace_subset_R rfl (fun Y hY => subset_unionAll hY) hX
        have hnd := barFamily_nodup (fiberTrace_nodup hF'.1.1.1 15 15) hsub_ft
        have hic := barFamily_intersectionClosed (R := R') (fiberTrace_unionClosed hF'.1.1.2.2.2 15 15)
        have hH3 := lem_top_fiber_h3 hF' hlen' hle' hK'eq.symm (by decide)
        have hcbar := lem_maxAvoid_cbar_top hF' hlen' hle' (by rw [hK'eq]; exact subsetMask_refl 15)
        have hprop := prop_p3_n35b (fun u => sdiffMask R' (sdiffMask (maxAvoid F' u) 15))
          (by omega) hnd hcbar.1 hic (fun D hD => barFamily_subset hD) hH3
          hcbar.2.1 hcbar.2.2.1 hcbar.2.2.2.1 hcbar.2.2.2.2
        have hAlen := hprop.2.2.1
        rw [barFamily_length] at hAlen
        change ((fiberTrace F' 15 15).length : Int) = _
        rw [hAlen]
        simp only [Int.natCast_add]; rfl
      have h1ab : 1 + a + b ≥ maskCard R' + 1 := by dsimp only [a, b, A15, R']; omega
      have hz15_lb : z 15 ≥ (maskCard R' : Int) + 1 := by omega
      let d3 : Int := W3 - 4
      let d4 : Int := z 15 - ((maskCard R' : Int) + 1)
      let e0 : Int := 1 - z 0
      have hd4 : d4 ≥ 0 := by dsimp only [d4]; omega
      have he0 : e0 ≥ 0 := by dsimp only [e0, z]; omega
      have hW1_eq : W1 = 2 * (maskCard R' : Int) + 4 + d3 + 2 * d4 + 2 * e0 := by
        dsimp only [d3, d4, e0]; omega
      have hW1_ge4 : ([1, 2, 4, 8].map z).sum ≥ 4 := by
        have hsum_w1 : ([1, 2, 4, 8].map z).sum = W1 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; dsimp only [W1]; omega
        have hd3_nn : d3 ≥ 0 := by
          have h7 := (hwt3_each 7 (by simp)).1
          have h11 := (hwt3_each 11 (by simp)).1
          have h13 := (hwt3_each 13 (by simp)).1
          have h14 := (hwt3_each 14 (by simp)).1
          dsimp only [d3, W3, z]; omega
        rw [hsum_w1, hW1_eq]; omega
      have hwt1_bd_each : ∀ p ∈ [1, 2, 4, 8], (fiberTrace F' 15 p).length > 0 →
          fiberDelta8 F' 15 R' p ≤ 4 * (maskCard R' : Int) * z p - 8 * (z p - 1) * (z p - 1) := by
        intro p hp hp_pos
        have hp_sub : subsetMask p 15 = true := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        have hp_codim : maskCard (sdiffMask 15 p) ≥ 3 := by
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          rcases List.mem_cons.mp hp with rfl | hp; · decide
          simp at hp; subst hp; decide
        have hH2 := (lem_full_top_fiber_h2 hF' hlen' hle'
          (by rw [hK'eq]; exact subsetMask_refl 15) hp_sub hp_codim).1
        have hne : fiberTrace F' 15 p ≠ [] := List.ne_nil_of_length_pos hp_pos
        have hsub_ft : ∀ S ∈ fiberTrace F' 15 p, subsetMask S R' = true :=
          fun S hS => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hS
        have hav := lem_h2_avoidance_sum (fiberTrace_nodup hF'.1.1.1 15 p) hne
          (fiberTrace_unionClosed hF'.1.1.2.2.2 15 p) hH2 hsub_ft
        have hsq : Int.ofNat (((fiberTrace F' 15 p).length - 1) * ((fiberTrace F' 15 p).length - 1)) =
            (z p - 1) * (z p - 1) := by
          dsimp only [z]
          simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
          have : ((↑((fiberTrace F' 15 p).length - 1) : Int)) = ↑(fiberTrace F' 15 p).length - 1 := by omega
          rw [this]
        rw [hsq] at hav
        dsimp only [fiberDelta8]
        have hav8 := Int.mul_le_mul_of_nonneg_left hav (by decide : (0 : Int) ≤ 8)
        simp only [Int.ofNat_eq_natCast] at hav8
        dsimp only [z] at hav8 ⊢
        grind
      have hwt1 := k4_wt1_delta8_sum_le (fun _ => rfl) hwt1_bd_each hW1_ge4
      have hsum_w1 : ([1, 2, 4, 8].map z).sum = W1 := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; dsimp only [W1]; omega
      rw [hsum_w1] at hwt1
      have hwt3 :
          fiberDelta8 F' 15 R' 7 + fiberDelta8 F' 15 R' 11 +
          fiberDelta8 F' 15 R' 13 + fiberDelta8 F' 15 R' 14 ≤
          4 * (maskCard R' : Int) * d3 - 16 * (maskCard R' : Int) := by
        have h7 := (hwt3_each 7 (by simp)).2
        have h11 := (hwt3_each 11 (by simp)).2
        have h13 := (hwt3_each 13 (by simp)).2
        have h14 := (hwt3_each 14 (by simp)).2
        dsimp only [d3, W3, z]
        grind
      have hcancel := k4_wt13_zero_excess_cancellation (maskCard R' : Int) d3 d4 e0 (by omega) hd4 he0
      dsimp only at hcancel
      rw [← hW1_eq] at hcancel
      have hwt13 :
          ([1, 2, 4, 8].map (fiberDelta8 F' 15 R')).sum +
          (fiberDelta8 F' 15 R' 7 + fiberDelta8 F' 15 R' 11 +
           fiberDelta8 F' 15 R' 13 + fiberDelta8 F' 15 R' 14) ≤ 0 := by
        grind
      rw [hsum16, htop_eq] at hglob
      have htot : 3 * (maskCard R' : Int) * (maskCard R' : Int) + 4 * (maskCard R' : Int) - 16 +
          (8 * ((maskCard R' : Int) + ((barSum A15 - maskCard R' : Nat) : Int)) -
           4 * (maskCard R' : Int) * (1 + (a : Int) + (b : Int))) ≥ 0 := by
        grind
      exact thm_pillar3_r_ge_24_extinction (maskCard R') a b
        ((barSum A15 - maskCard R' : Nat) : Int)
        hr' ha1 har hblo (fun _ => hbhi) hS_nn hb0 hSab hquad htot

end FranklHeight5
