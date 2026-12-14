import FranklHeight5.ICFiber
import FranklHeight5.Pillar1Extinction

/-!
# Pillar 2 Structural Fiber Lemmas

Self-contained structural lemmas for Pillar 2 (`|K| >= 5` Full-Top extinction):
- `relabel_minimalCounterexample`: coordinate relabeling to `List.range coords.length`
- `fiberTrace_mem_iff`: membership characterization in `S`-trace fibers
- `lem_full_top_coatom_mem` & `lem_full_top_top_lb`: coatom/full-top fiber lower bounds
- `lem_full_top_fiber_h2`: height-2 and `r' = 0` bounds when `|S \ m| >= 3`
- `lem_full_top_6chain`: 6-chain suppression for `q < p` with `|S \ p| >= 3`
- `lem_p2_n15d`: `z_0 <= 1` when `|K| >= 4` via `lem_ji_decomp` and `lem_rho_c_ge_3`
- `lem_p2_n16b`: `|S| = 5` heavy-singleton suppression
- `lem_p2_n20a`: `N20(a)` bipartite intersection-closed fiber lower bound
-/

namespace FranklHeight5

/-! ## Small Bitmask and List Helpers -/

private theorem getD_mem_of_lt {α : Type} {L : List α} {i : Nat} (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' => exact List.mem_cons_of_mem _ (ih (by simp at hi; omega))

private theorem exists_getD_eq {L : List Nat} {u : Nat} (hu : u ∈ L) :
    ∃ j < L.length, L.getD j 0 = u := by
  induction L with
  | nil => cases hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with rfl | ht
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, hje⟩ := ih ht
      exact ⟨j + 1, by simp; omega, hje⟩

private theorem mem_two_ne_of_nodup {L : List Nat} (hnd : L.Nodup) (hlen : L.length ≥ 2) (m : Nat) :
    ∃ x ∈ L, x ≠ m := by
  cases L with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      by_cases ha : a = m
      · have hnd' := List.nodup_cons.mp hnd
        exact ⟨b, by simp, fun hb => hnd'.1 (by rw [ha, ← hb]; simp)⟩
      · exact ⟨a, by simp, ha⟩

private theorem bits_ge1 {m : Nat} (h : maskCard m ≥ 1) :
    ∃ x, memBit x m = true := by
  have hm : maskElems m ≠ [] := by
    intro he; unfold maskCard at h; rw [he, List.length_nil] at h; omega
  match hL : maskElems m with
  | [] => exact absurd hL hm
  | x :: _ => exact ⟨x, mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem bits_ge2 {m : Nat} (h : maskCard m ≥ 2) :
    ∃ x y, x ≠ y ∧ memBit x m = true ∧ memBit y m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_] => unfold maskCard at h; rw [hL] at h; simp at h
  | x :: y :: _ =>
    have hnd := maskElems_nodup m; rw [hL] at hnd
    have hne : x ≠ y := fun heq => (List.nodup_cons.mp hnd).1 (by rw [heq]; simp)
    exact ⟨x, y, hne, mem_maskElems.mp (by rw [hL]; simp), mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem bits_ge3 {m : Nat} (h : maskCard m ≥ 3) :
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

private theorem bits_ge4 {m : Nat} (h : maskCard m ≥ 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      memBit a m = true ∧ memBit b m = true ∧ memBit c m = true ∧ memBit d m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_, _] => unfold maskCard at h; rw [hL] at h; simp at h
  | [_, _, _] => unfold maskCard at h; rw [hL] at h; simp at h
  | a :: b :: c :: d :: _ =>
    have hnd := maskElems_nodup m; rw [hL] at hnd
    have h1 := List.nodup_cons.mp hnd
    have h2 := List.nodup_cons.mp h1.2
    have h3 := List.nodup_cons.mp h2.2
    refine ⟨a, b, c, d,
      fun e => h1.1 (by rw [e]; simp), fun e => h1.1 (by rw [e]; simp), fun e => h1.1 (by rw [e]; simp),
      fun e => h2.1 (by rw [e]; simp), fun e => h2.1 (by rw [e]; simp), fun e => h3.1 (by rw [e]; simp),
      mem_maskElems.mp (by rw [hL]; simp), mem_maskElems.mp (by rw [hL]; simp),
      mem_maskElems.mp (by rw [hL]; simp), mem_maskElems.mp (by rw [hL]; simp)⟩

/-! ## Relabeling a Minimal Counterexample -/

theorem relabel_minimalCounterexample {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {coords : List Nat} (hnd_c : coords.Nodup)
    (hcov : ∀ x, memBit x (unionAll F) = true ↔ x ∈ coords) :
    let F' := relabelFamily coords F
    MinimalCounterexample 5 F' ∧ F'.length = 2 * t ∧ (∀ i, freq F' i ≤ t) ∧
    (∀ j, memBit j (unionAll F') = true ↔ j < coords.length) ∧
    maskCard (unionAll F') = coords.length ∧
    (∀ j < coords.length, freq F' j = freq F (coords.getD j 0)) ∧
    (∀ j < coords.length, memBit j (critMask F' t) = memBit (coords.getD j 0) (critMask F t)) ∧
    (∀ j, coords.length ≤ j → memBit j (critMask F' t) = false) := by
  intro F'
  have hcov_idx : ∀ x, memBit x (unionAll F) = true → ∃ i < coords.length, coords.getD i 0 = x :=
    fun x hx => exists_getD_eq ((hcov x).mp hx)
  have hsub : ∀ a ∈ F, subsetMask a (unionAll F) = true := fun a ha => subset_unionAll ha
  have hcr : ∀ x ∈ coords, memBit x (unionAll F) = true := fun x hx => (hcov x).mpr hx
  have hF'_len : F'.length = F.length := List.length_map _
  have hne' : F' ≠ [] := fun hem => hF.1.1.2.1 (by
    have h0 : F.length = 0 := by rw [← hF'_len, hem, List.length_nil]
    exact List.eq_nil_of_length_eq_zero h0)
  have hce' : IsCounterexample 5 F' :=
    ⟨⟨relabelFamily_nodup hF.1.1.1 hcov_idx hsub, hne',
      relabelFamily_emptySetFree hF.1.1.2.2.1 hcov_idx hsub,
      relabelFamily_unionClosed hF.1.1.2.2.2⟩,
     relabelFamily_height hcov_idx hsub hF.1.2.1,
     fun hm => hF.1.2.2 ((relabelFamily_strictMajority hcov_idx hsub hcr).mp hm)⟩
  have hU'_iff : ∀ j, memBit j (unionAll F') = true ↔ j < coords.length := by
    intro j
    rw [show F' = relabelFamily coords F from rfl, relabelFamily_unionAll, memBit_relabelMask]
    by_cases hj : j < coords.length
    · have hmem : memBit (coords.getD j 0) (unionAll F) = true := hcr _ (getD_mem_of_lt 0 hj)
      simpa [hj] using hmem
    · simp [hj]
  have hcard' : maskCard (unionAll F') = coords.length := by
    have h1 := nodup_length_eq_of_iff (maskElems_nodup (unionAll F')) List.nodup_range
      (fun j => by rw [mem_maskElems, List.mem_range, hU'_iff j])
    simpa [maskCard] using h1
  have hcard : maskCard (unionAll F) = coords.length := by
    have h1 := nodup_length_eq_of_iff (maskElems_nodup (unionAll F)) hnd_c
      (fun x => by rw [mem_maskElems, hcov x])
    simpa [maskCard] using h1
  have hmin' : MinimalCounterexample 5 F' :=
    ⟨hce', fun G hG => hF'_len ▸ hF.2.1 G hG,
      fun G hG hGL => by rw [hcard', ← hcard]; exact hF.2.2 G hG (by rw [← hF'_len]; exact hGL)⟩
  have hle' : ∀ i, freq F' i ≤ t := fun i => by
    by_cases hi : i < coords.length
    · rw [show F' = relabelFamily coords F from rfl, relabelFamily_freq hi]; exact hle _
    · rw [show F' = relabelFamily coords F from rfl, relabelFamily_freq_ge (by omega)]; omega
  refine ⟨hmin', by omega, hle', hU'_iff, hcard', fun j hj => relabelFamily_freq hj, ?_, ?_⟩
  · intro j hj
    rw [memBit_critMask, memBit_critMask, (hU'_iff j).mpr hj, hcr _ (getD_mem_of_lt 0 hj),
        relabelFamily_freq hj]
  · intro j hj
    rw [memBit_critMask]
    have hf : memBit j (unionAll F') = false := by
      cases hb : memBit j (unionAll F') with
      | false => rfl
      | true => have := (hU'_iff j).mp hb; omega
    simp [hf]

/-! ## Full-Top Fiber Lemmas -/

theorem fiberTrace_mem_iff {F : Family} {S p A : Nat} (hpS : subsetMask p S = true) :
    A ∈ fiberTrace F S p ↔ subsetMask A (sdiffMask (unionAll F) S) = true ∧ (A ||| p) ∈ F := by
  constructor
  · intro hA
    refine ⟨fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hA, ?_⟩
    unfold fiberTrace at hA; rw [List.mem_map] at hA
    rcases hA with ⟨X, hX, rfl⟩
    have hX' := List.mem_filter.mp hX
    have hXS := beq_iff_eq.mp hX'.2
    have heq : (sdiffMask X S ||| p) = X := by
      apply mask_ext.mp; intro z
      have hz := congrArg (memBit z) hXS
      simp only [memBit_or, memBit_sdiffMask, memBit_and] at hz ⊢
      cases hX : memBit z X <;> cases hS : memBit z S <;> cases hp : memBit z p <;>
        simp [hX, hS, hp] at hz ⊢
    rw [heq]; exact hX'.1
  · rintro ⟨hAR, hApF⟩
    unfold fiberTrace; rw [List.mem_map]
    refine ⟨A ||| p, List.mem_filter.mpr ⟨hApF, beq_iff_eq.mpr ?_⟩, ?_⟩
    · apply mask_ext.mp; intro z
      simp only [memBit_and, memBit_or]
      by_cases hzS : memBit z S = true
      · have hzA : memBit z A = false := by
          cases hza : memBit z A with
          | false => rfl
          | true =>
            have hmem := memBit_of_subsetMask hAR hza
            rw [memBit_sdiffMask, hzS] at hmem; simp at hmem
        simp only [hzA, hzS, Bool.false_or, Bool.and_true]
      · have hzp : memBit z p = false := by
          cases hz : memBit z p with
          | false => rfl
          | true => exact absurd (memBit_of_subsetMask hpS hz) hzS
        simp [hzS, hzp]
    · apply mask_ext.mp; intro z
      simp only [memBit_sdiffMask, memBit_or]
      by_cases hzA : memBit z A = true
      · have hmem := memBit_of_subsetMask hAR hzA
        rw [memBit_sdiffMask, Bool.and_eq_true] at hmem
        simp [hzA, hmem.2]
      · cases hzp : memBit z p with
        | false => simp [hzA]
        | true => simp [hzA, memBit_of_subsetMask hpS hzp]

private theorem topAvoid_union_mem {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y) :
    sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)) ∈ F := by
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  have hmem := (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1
  rw [thm_all_pairs_full_top hF hlen hle hxK hyK hne] at hmem
  exact (List.mem_filter.mp hmem).1

private theorem coatom_mem {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x : Nat} (hxK : memBit x (critMask F t) = true) :
    sdiffMask (unionAll F) (1 <<< x) ∈ F := by
  have ht9 := lem_min5_t_ge_9 hF hlen
  have ⟨_, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  rw [← thm_critical_coatom hF hlen hle hxK]
  exact maxAvoid_mem hF.1.1.2.2.2 (by omega)

private theorem crit_mem_U {F : Family} {t x : Nat} (hxK : memBit x (critMask F t) = true) :
    memBit x (unionAll F) = true :=
  ((memBit_critMask_iff F t x).mp hxK).1

theorem lem_full_top_coatom_mem {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S m : Nat} (hSK : subsetMask S (critMask F t) = true) (hmS : subsetMask m S = true)
    (h1 : 1 ≤ maskCard (sdiffMask S m)) (h2 : maskCard (sdiffMask S m) ≤ 2) :
    (fiberTrace F S m).length ≥ 1 := by
  let U := unionAll F
  let R' := sdiffMask U S
  have hRR : subsetMask R' R' = true := subsetMask_refl R'
  have hmem : R' ∈ fiberTrace F S m := by
    rw [fiberTrace_mem_iff hmS]
    refine ⟨hRR, ?_⟩
    have hDsub : subsetMask (sdiffMask S m) S = true :=
      subsetMask_iff.mpr fun z hz => by rw [memBit_sdiffMask, Bool.and_eq_true] at hz; exact hz.1
    by_cases hc1 : maskCard (sdiffMask S m) = 1
    · obtain ⟨x, hxD⟩ := bits_ge1 h1
      have hxK : memBit x (critMask F t) = true :=
        memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hxD)
      have hDeq : sdiffMask S m = 1 <<< x := by
        refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
          (by rw [maskCard_one_shiftLeft, hc1])).symm
        rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
      have heq : (R' ||| m) = sdiffMask U (1 <<< x) := by
        apply mask_ext.mp; intro z
        dsimp only [R', U]
        have hdz := congrArg (memBit z) hDeq
        simp only [memBit_or, memBit_sdiffMask, memBit_one_shiftLeft] at hdz ⊢
        by_cases hzS : memBit z S = true
        · have hzU : memBit z (unionAll F) = true := crit_mem_U (memBit_of_subsetMask hSK hzS)
          by_cases hzm : memBit z m = true
          · have hzx : (z == x) = false := by
              cases hb : (z == x) <;> simp [hb, hzS, hzm] at hdz ⊢
            simp [hzS, hzU, hzm, hzx]
          · simp [hzS, hzU, hzm] at hdz ⊢; exact hdz
        · have hzm : memBit z m = false := by
            cases hm : memBit z m with
            | false => rfl
            | true => exact absurd (memBit_of_subsetMask hmS hm) hzS
          have hzx : (z == x) = false := by
            cases hb : (z == x) with
            | false => rfl
            | true => simp [hb, hzS] at hdz
          simp [hzS, hzm, hzx]
      rw [heq]; exact coatom_mem hF hlen hle hxK
    · have hc2 : maskCard (sdiffMask S m) = 2 := by omega
      obtain ⟨x, y, hne, hxD, hyD⟩ := bits_ge2 (by omega : maskCard (sdiffMask S m) ≥ 2)
      have hxK : memBit x (critMask F t) = true :=
        memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hxD)
      have hyK : memBit y (critMask F t) = true :=
        memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hyD)
      have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
        by_cases hzx : z = x <;> simp [hzx, hne]
      have hDeq : sdiffMask S m = ((1 <<< x) ||| (1 <<< y)) := by
        refine (eq_of_subset_of_maskCard_eq (or_subsetMask_iff.mpr ⟨?_, ?_⟩)
          (by rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft, hc2])).symm
        · exact subsetMask_iff.mpr fun z hz => by
            rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
        · exact subsetMask_iff.mpr fun z hz => by
            rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hyD
      have heq : (R' ||| m) = sdiffMask U ((1 <<< x) ||| (1 <<< y)) := by
        apply mask_ext.mp; intro z
        dsimp only [R', U]
        have hdz := congrArg (memBit z) hDeq
        simp only [memBit_or, memBit_sdiffMask, memBit_one_shiftLeft] at hdz ⊢
        by_cases hzS : memBit z S = true
        · have hzU : memBit z (unionAll F) = true := crit_mem_U (memBit_of_subsetMask hSK hzS)
          cases hzm : memBit z m <;> cases hzx : (z == x) <;> cases hzy : (z == y) <;>
            simp [hzS, hzU, hzm, hzx, hzy] at hdz ⊢
        · have hzm : memBit z m = false := by
            cases hm : memBit z m with
            | false => rfl
            | true => exact absurd (memBit_of_subsetMask hmS hm) hzS
          have hzxy : ((z == x) || (z == y)) = false := by
            cases hb : ((z == x) || (z == y)) with
            | false => rfl
            | true => simp [hb, hzS] at hdz
          simp [hzS, hzm, hzxy]
      rw [heq]; exact topAvoid_union_mem hF hlen hle hxK hyK hne
  cases hL : fiberTrace F S m with
  | nil => rw [hL] at hmem; cases hmem
  | cons _ _ => simp

theorem lem_full_top_top_lb {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S : Nat} (hSK : subsetMask S (critMask F t) = true) :
    (fiberTrace F S S).length ≥ maskCard (sdiffMask (unionAll F) S) + 1 := by
  let U := unionAll F
  let R' := sdiffMask U S
  have ht9 := lem_min5_t_ge_9 hF hlen
  have hS_max : ∀ u, memBit u R' = true → subsetMask S (maxAvoid F u) = true := by
    intro u huR
    rw [memBit_sdiffMask, Bool.and_eq_true] at huR
    have huU : memBit u U = true := huR.1
    have huS : memBit u S = false := by simpa using huR.2
    rw [subsetMask_iff]; intro x hxS
    have hxK := memBit_of_subsetMask hSK hxS
    have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
    have hne : x ≠ u := fun heq => by subst heq; rw [hxS] at huS; cases huS
    exact Classical.byContradiction fun hx_av => by
      have hx0 : memBit x (maxAvoid F u) = false := by
        cases hb : memBit x (maxAvoid F u) <;> simp_all
      have hsub_f : ∀ A ∈ F.filter (memBit x), A ∈ F.filter (memBit u) := by
        intro A hA
        have hA' := List.mem_filter.mp hA
        refine List.mem_filter.mpr ⟨hA'.1, Classical.byContradiction fun hAu => by
          have hAu0 : memBit u A = false := by cases hb : memBit u A <;> simp_all
          have hsubA := subset_maxAvoid hA'.1 hAu0
          have hxA1 := memBit_of_subsetMask hsubA hA'.2
          rw [hx0] at hxA1; cases hxA1⟩
      obtain ⟨A0, hA0F, hdiff⟩ := lem_separating hF hxU huU hne
      have hA0x : memBit x A0 = false := Classical.byContradiction fun hx1 => by
        have hx1' : memBit x A0 = true := by cases hb : memBit x A0 <;> simp_all
        have hu1 := (List.mem_filter.mp (hsub_f A0 (List.mem_filter.mpr ⟨hA0F, hx1'⟩))).2
        exact hdiff (hx1'.trans hu1.symm)
      have hA0u : memBit u A0 = true := by
        cases hu1 : memBit u A0 with
        | true => rfl
        | false => exact False.elim (hdiff (hA0x.trans hu1.symm))
      have hsub_er : ∀ A ∈ F.filter (memBit x), A ∈ (F.filter (memBit u)).erase A0 := fun A hA =>
        (mem_erase_iff_of_nodup (hF.1.1.1.filter _)).mpr
          ⟨(fun heq => by subst heq; rw [(List.mem_filter.mp hA).2] at hA0x; cases hA0x), hsub_f A hA⟩
      have hle_len := nodup_length_le_of_subset (hF.1.1.1.filter _) hsub_er
      have her_len := length_erase_add_one (List.mem_filter.mpr ⟨hA0F, hA0u⟩)
      have hfu := hle u
      have hfx' : (F.filter (memBit x)).length = t := hfx
      have hfu' : (F.filter (memBit u)).length ≤ t := hfu
      omega
  have hmem_fib : ∀ u ∈ maskElems R', (maxAvoid F u &&& R') ∈ fiberTrace F S S := by
    intro u hu
    have huR := mem_maskElems.mp hu
    rw [memBit_sdiffMask, Bool.and_eq_true] at huR
    rw [fiberTrace_mem_iff (subsetMask_refl S)]
    refine ⟨subsetMask_and_right _ _, ?_⟩
    have hult : freq F u < F.length := by have := hle u; rw [hlen]; omega
    have hCu_mem := maxAvoid_mem hF.1.1.2.2.2 hult
    have hS_Cu := hS_max u (mem_maskElems.mp hu)
    have heq : ((maxAvoid F u &&& R') ||| S) = maxAvoid F u := by
      apply mask_ext.mp; intro z
      dsimp only [R', U]
      simp only [memBit_or, memBit_and, memBit_sdiffMask]
      by_cases hzS : memBit z S = true
      · simp [hzS, memBit_of_subsetMask hS_Cu hzS]
      · have hzU : memBit z (maxAvoid F u) = true → memBit z (unionAll F) = true :=
          memBit_of_subsetMask (subset_unionAll hCu_mem)
        cases hzC : memBit z (maxAvoid F u) with
        | false => simp [hzS]
        | true => simp [hzS, hzU hzC]
    rw [heq]; exact hCu_mem
  let witness := R' :: (maskElems R').map (fun u => maxAvoid F u &&& R')
  have hnd_map : ((maskElems R').map (fun u => maxAvoid F u &&& R')).Nodup := by
    apply nodup_map_of_injOn (maskElems_nodup R')
    intro u hu v hv heq
    have huR := mem_maskElems.mp hu; have hvR := mem_maskElems.mp hv
    have huU : memBit u U = true := by rw [memBit_sdiffMask, Bool.and_eq_true] at huR; exact huR.1
    have hvU : memBit v U = true := by rw [memBit_sdiffMask, Bool.and_eq_true] at hvR; exact hvR.1
    exact Classical.byContradiction fun hne => by
      have hCu_eq : maxAvoid F u = maxAvoid F v := by
        apply mask_ext.mp; intro z
        dsimp only [R', U] at heq
        have hz := congrArg (memBit z) heq
        simp only [memBit_and, memBit_sdiffMask] at hz
        by_cases hzS : memBit z S = true
        · rw [memBit_of_subsetMask (hS_max u huR) hzS, memBit_of_subsetMask (hS_max v hvR) hzS]
        · have hult : freq F u < F.length := by have := hle u; rw [hlen]; omega
          have hvlt : freq F v < F.length := by have := hle v; rw [hlen]; omega
          have hu1 := memBit_of_subsetMask (x := z) (subset_unionAll (maxAvoid_mem hF.1.1.2.2.2 hult))
          have hv1 := memBit_of_subsetMask (x := z) (subset_unionAll (maxAvoid_mem hF.1.1.2.2.2 hvlt))
          cases hzu : memBit z (maxAvoid F u) <;> cases hzv : memBit z (maxAvoid F v) <;>
            simp [hzS, hzu, hzv] at hz ⊢
          · simp [hv1 hzv] at hz
          · simp [hu1 hzu] at hz
      exact maxAvoid_ne_of_ne hF huU hvU hne hCu_eq
  have hR_notin : R' ∉ (maskElems R').map (fun u => maxAvoid F u &&& R') := by
    rw [List.mem_map]; rintro ⟨u, hu, heq⟩
    have huR := mem_maskElems.mp hu
    have hbit := congrArg (memBit u) heq
    rw [memBit_and, maxAvoid_avoid, Bool.false_and, huR] at hbit
    cases hbit
  have hnd_w : witness.Nodup := List.nodup_cons.mpr ⟨hR_notin, hnd_map⟩
  have hsub_w : ∀ A ∈ witness, A ∈ fiberTrace F S S := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hmap
    · rw [fiberTrace_mem_iff (subsetMask_refl S)]
      refine ⟨subsetMask_refl R', ?_⟩
      have heq : (R' ||| S) = U := by
        apply mask_ext.mp; intro z; dsimp only [R', U]; rw [memBit_or, memBit_sdiffMask]
        by_cases hzS : memBit z S = true
        · have hzU := crit_mem_U (memBit_of_subsetMask hSK hzS); simp [hzS, hzU]
        · cases memBit z (unionAll F) <;> simp [hzS]
      rw [heq]; exact unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
    · rw [List.mem_map] at hmap
      rcases hmap with ⟨u, hu, rfl⟩
      exact hmem_fib u hu
  have hle_w := nodup_length_le_of_subset hnd_w hsub_w
  dsimp only [witness] at hle_w
  simp only [List.length_cons, List.length_map] at hle_w
  exact hle_w

private theorem extend_six_chain_false {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S p : Nat} (hSK : subsetMask S (critMask F t) = true) (_hpS : subsetMask p S = true)
    (hp3 : maskCard (sdiffMask S p) ≥ 3)
    {A1 A2 A3 : Nat}
    (hA1F : A1 ∈ F) (hA2F : A2 ∈ F) (hA3F : A3 ∈ F)
    (h12 : strictSubsetMask A1 A2 = true) (h23 : strictSubsetMask A2 A3 = true)
    (hA3sub : subsetMask A3 (sdiffMask (unionAll F) (sdiffMask S p)) = true) : False := by
  let U := unionAll F
  obtain ⟨x, y, w, hxy, hxw, hyw, hxD, hyD, hwD⟩ := bits_ge3 hp3
  have hDsub : subsetMask (sdiffMask S p) S = true :=
    subsetMask_iff.mpr fun z hz => by rw [memBit_sdiffMask, Bool.and_eq_true] at hz; exact hz.1
  have hxK := memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hxD)
  have hyK := memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hyD)
  have hwK := memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hwD)
  let Txy := sdiffMask U ((1 <<< x) ||| (1 <<< y))
  let Cx := sdiffMask U (1 <<< x)
  have hTxyF : Txy ∈ F := topAvoid_union_mem hF hlen hle hxK hyK hxy
  have hCxF : Cx ∈ F := coatom_mem hF hlen hle hxK
  have hUF : U ∈ F := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
  have h3T : strictSubsetMask A3 Txy = true := by
    refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_iff.mpr fun z hz => ?_⟩
    · intro heq
      have hwT : memBit w A3 = true := by
        rw [heq]; dsimp only [Txy, U]
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        simp [crit_mem_U hwK, hxw.symm, hyw.symm]
      have hw1 := memBit_of_subsetMask hA3sub hwT
      rw [memBit_sdiffMask, hwD] at hw1; simp at hw1
    · have hzD := memBit_of_subsetMask hA3sub hz
      rw [memBit_sdiffMask, Bool.and_eq_true] at hzD
      dsimp only [Txy, U]
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
      refine (Bool.and_eq_true _ _).mpr ⟨hzD.1, ?_⟩
      by_cases hzx : z = x
      · subst hzx; rw [hxD] at hzD; simp at hzD
      · by_cases hzy : z = y
        · subst hzy; rw [hyD] at hzD; simp at hzD
        · simp [hzx, hzy]
  have hTC : strictSubsetMask Txy Cx = true := by
    refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_iff.mpr fun z hz => ?_⟩
    · intro heq
      have hyC : memBit y Cx = true := by
        dsimp only [Cx, U]; rw [memBit_sdiffMask, memBit_one_shiftLeft]
        simp [crit_mem_U hyK, hxy.symm]
      rw [← heq] at hyC; dsimp only [Txy, U] at hyC
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hyC
      simp at hyC
    · dsimp only [Txy, Cx, U] at hz ⊢
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hz
      have hz' := (Bool.and_eq_true _ _).mp hz
      rw [memBit_sdiffMask, memBit_one_shiftLeft]
      refine (Bool.and_eq_true _ _).mpr ⟨hz'.1, ?_⟩
      by_cases hzx : z = x <;> simp [hzx] at hz' ⊢
  have hCU : strictSubsetMask Cx U = true := by
    refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_iff.mpr fun z hz => ?_⟩
    · intro heq
      have hxU : memBit x U = true := crit_mem_U hxK
      rw [← heq] at hxU; dsimp only [Cx] at hxU
      rw [memBit_sdiffMask, memBit_one_shiftLeft] at hxU; simp at hxU
    · dsimp only [Cx, U] at hz ⊢; rw [memBit_sdiffMask] at hz; exact ((Bool.and_eq_true _ _).mp hz).1
  have hch : StrictChain [A1, A2, A3, Txy, Cx, U] :=
    StrictChain.cons h12 (StrictChain.cons h23 (StrictChain.cons h3T
      (StrictChain.cons hTC (StrictChain.cons hCU (StrictChain.singleton U)))))
  have hc : ∀ z ∈ [A1, A2, A3, Txy, Cx, U], z ∈ F := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz; · exact hA1F
    rcases List.mem_cons.mp hz with rfl | hz; · exact hA2F
    rcases List.mem_cons.mp hz with rfl | hz; · exact hA3F
    rcases List.mem_cons.mp hz with rfl | hz; · exact hTxyF
    rcases List.mem_cons.mp hz with rfl | hz; · exact hCxF
    simp at hz; subst hz; exact hUF
  have hlen5 := hF.1.2.1 _ hc hch
  simp at hlen5

private theorem strict_lift_or {R' m a b : Nat} (ha : subsetMask a R' = true)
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
      cases h : memBit z a <;> simp_all; have := congrArg (memBit z) hm
      rw [memBit_and, memBit_zero, memBit_of_subsetMask ha h, hzm] at this; cases this
    have hb0 : memBit z b = false := by
      cases h : memBit z b <;> simp_all; have := congrArg (memBit z) hm
      rw [memBit_and, memBit_zero, memBit_of_subsetMask hb h, hzm] at this; cases this
    rw [ha0, hb0]
  · simp [hzm] at hz; exact hz

private theorem rprime_disjoint_S {U S m : Nat} (hmS : subsetMask m S = true) :
    (sdiffMask U S &&& m) = 0 := by
  apply mask_ext.mp; intro z
  rw [memBit_and, memBit_zero, memBit_sdiffMask]
  cases hzm : memBit z m with
  | false => simp
  | true => simp [memBit_of_subsetMask hmS hzm]

private theorem rprime_or_p_sub_sdiff_diff {U S p a : Nat}
    (hSU : subsetMask S U = true) (hpS : subsetMask p S = true)
    (haR : subsetMask a (sdiffMask U S) = true) :
    subsetMask (a ||| p) (sdiffMask U (sdiffMask S p)) = true := by
  rw [or_subsetMask_iff]; constructor
  · rw [subsetMask_iff]; intro z hz
    have hzR := memBit_of_subsetMask haR hz
    rw [memBit_sdiffMask, Bool.and_eq_true] at hzR
    rw [memBit_sdiffMask, memBit_sdiffMask, hzR.1]; simp [hzR.2]
  · rw [subsetMask_iff]; intro z hz
    have hzS := memBit_of_subsetMask hpS hz
    rw [memBit_sdiffMask, memBit_sdiffMask, memBit_of_subsetMask hSU hzS, hz]; simp

theorem lem_full_top_fiber_h2 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S m : Nat} (hSK : subsetMask S (critMask F t) = true) (hmS : subsetMask m S = true)
    (h3 : maskCard (sdiffMask S m) ≥ 3) :
    HeightAtMost (fiberTrace F S m) 2 ∧
    (fiberTrace F S m).length ≤ maskCard (sdiffMask (unionAll F) S) + 1 ∧
    (sdiffMask (unionAll F) S = 0 → (fiberTrace F S 0).length = 0) := by
  let U := unionAll F
  let R' := sdiffMask U S
  have hSU : subsetMask S U = true := subsetMask_iff.mpr fun z hz => crit_mem_U (memBit_of_subsetMask hSK hz)
  have hH2 : HeightAtMost (fiberTrace F S m) 2 := by
    intro c hc hch
    exact Classical.byContradiction fun hgt => by
      cases hch with
      | nil => simp at hgt
      | singleton => simp at hgt
      | @cons a1 a2 rest h12 hrest =>
        cases hrest with
        | singleton => simp at hgt
        | @cons _ a3 _ h23 _ =>
          have ha1 := (fiberTrace_mem_iff hmS).mp (hc a1 (by simp))
          have ha2 := (fiberTrace_mem_iff hmS).mp (hc a2 (by simp))
          have ha3 := (fiberTrace_mem_iff hmS).mp (hc a3 (by simp))
          have hdisj := rprime_disjoint_S (U := U) hmS
          exact extend_six_chain_false hF hlen hle hSK hmS h3 ha1.2 ha2.2 ha3.2
            (strict_lift_or ha1.1 ha2.1 hdisj h12) (strict_lift_or ha2.1 ha3.1 hdisj h23)
            (rprime_or_p_sub_sdiff_diff hSU hmS ha3.1)
  have hub : (fiberTrace F S m).length ≤ maskCard R' + 1 := by
    by_cases hem : fiberTrace F S m = []
    · rw [hem, List.length_nil]; omega
    · have hcnt := lem_h2_count (fiberTrace_nodup hF.1.1.1 S m) hem
        (fiberTrace_unionClosed hF.1.1.2.2.2 S m) hH2
      have hsub : subsetMask (unionAll (fiberTrace F S m)) R' = true :=
        unionAll_subset_iff.mpr fun a ha => ((fiberTrace_mem_iff hmS).mp ha).1
      have hcard := maskCard_le_of_subset hsub
      omega
  refine ⟨hH2, hub, fun hr0 => ?_⟩
  cases hL : fiberTrace F S 0 with
  | nil => rfl
  | cons a _ =>
    exfalso
    have ha := (fiberTrace_mem_iff (subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h)).mp
      (hL ▸ List.mem_cons.mpr (Or.inl rfl))
    have ha0 : a = 0 := by
      have hsub0 : subsetMask a 0 = true := by dsimp only [R'] at *; rw [← hr0]; exact ha.1
      apply mask_ext.mp; intro z; rw [memBit_zero]
      cases hza : memBit z a with
      | false => rfl
      | true => have := memBit_of_subsetMask hsub0 hza; rw [memBit_zero] at this; cases this
    have h0F : 0 ∈ F := by
      have h2 := ha.2; rw [ha0] at h2; simpa using h2
    exact hF.1.1.2.2.1 h0F

theorem lem_full_top_6chain {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S q p : Nat} (hSK : subsetMask S (critMask F t) = true)
    (hqp : subsetMask q p = true) (hpS : subsetMask p S = true) (hne : q ≠ p)
    (hp3 : maskCard (sdiffMask S p) ≥ 3) (hp_pos : (fiberTrace F S p).length ≥ 1) :
    (fiberTrace F S q).length ≤ 1 := by
  exact Classical.byContradiction fun hge2 => by
    let Fq := fiberTrace F S q
    let Fp := fiberTrace F S p
    let U := unionAll F
    let R' := sdiffMask U S
    have hFq_len : Fq.length ≥ 2 := by dsimp only [Fq]; omega
    have hFq_ne : Fq ≠ [] := fun hem => by rw [hem, List.length_nil] at hFq_len; omega
    have hMq_mem : unionAll Fq ∈ Fq := unionAll_mem hFq_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S q)
    obtain ⟨A1, hA1_mem, hA1_ne⟩ := mem_two_ne_of_nodup (fiberTrace_nodup hF.1.1.1 S q) hFq_len (unionAll Fq)
    have hA1_lt : strictSubsetMask A1 (unionAll Fq) = true :=
      strictSubsetMask_iff.mpr ⟨hA1_ne, subset_unionAll hA1_mem⟩
    have hFp_ne : Fp ≠ [] := fun hem => by dsimp only [Fp] at hem; rw [hem, List.length_nil] at hp_pos; omega
    obtain ⟨A3, hA3_mem⟩ : ∃ A3, A3 ∈ Fp := by
      cases hL : Fp with | nil => exact absurd hL hFp_ne | cons x _ => exact ⟨x, by simp⟩
    have hqS := subsetMask_trans hqp hpS
    have hA1 := (fiberTrace_mem_iff hqS).mp hA1_mem
    have hMq := (fiberTrace_mem_iff hqS).mp hMq_mem
    have hA3 := (fiberTrace_mem_iff hpS).mp hA3_mem
    have hSU : subsetMask S U = true := subsetMask_iff.mpr fun z hz => crit_mem_U (memBit_of_subsetMask hSK hz)
    have hunion_eq : ((unionAll Fq ||| A3) ||| p) = ((unionAll Fq ||| q) ||| (A3 ||| p)) := by
      apply mask_ext.mp; intro z; simp only [memBit_or]
      cases hzq : memBit z q with
      | false => cases memBit z (unionAll Fq) <;> cases memBit z A3 <;> cases memBit z p <;> simp
      | true =>
        have hzp := memBit_of_subsetMask hqp hzq
        simp [hzp]
    have hunion_F : ((unionAll Fq ||| A3) ||| p) ∈ F := by
      rw [hunion_eq]; exact hF.1.1.2.2.2 _ hMq.2 _ hA3.2
    have h23 : strictSubsetMask (unionAll Fq ||| q) ((unionAll Fq ||| A3) ||| p) = true := by
      refine strictSubsetMask_iff.mpr ⟨fun heq => hne ?_, or_subsetMask_iff.mpr ⟨subsetMask_trans (subsetMask_or_left _ _) (subsetMask_or_left _ _),
        subsetMask_trans hqp (subsetMask_or_right _ _)⟩⟩
      apply mask_ext.mp; intro z
      cases hzp : memBit z p with
      | false =>
        cases hzq : memBit z q with
        | false => rfl
        | true => exact (memBit_of_subsetMask hqp hzq).symm.trans hzp
      | true =>
        have hzS := memBit_of_subsetMask hpS hzp
        have hzMq : memBit z (unionAll Fq) = false := by
          cases hm : memBit z (unionAll Fq) with
          | false => rfl
          | true =>
            have := memBit_of_subsetMask hMq.1 hm
            rw [memBit_sdiffMask, hzS] at this; simp at this
        have hz_lhs := congrArg (memBit z) heq
        rw [memBit_or, memBit_or, memBit_or, hzMq, hzp, Bool.or_true, Bool.false_or] at hz_lhs
        exact hz_lhs
    have hA3_union_sub : subsetMask (unionAll Fq ||| A3) R' = true :=
      or_subsetMask_iff.mpr ⟨hMq.1, hA3.1⟩
    exact extend_six_chain_false hF hlen hle hSK hpS hp3 hA1.2 hMq.2 hunion_F
      (strict_lift_or hA1.1 hMq.1 (rprime_disjoint_S hqS) hA1_lt) h23
      (rprime_or_p_sub_sdiff_diff hSU hpS hA3_union_sub)

theorem lem_p2_n15d {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    (hK4 : maskCard (critMask F t) ≥ 4) :
    (fiberTrace F (critMask F t) 0).length ≤ 1 := by
  exact Classical.byContradiction fun hge2 => by
    let K := critMask F t
    let U := unionAll F
    let R := sdiffMask U K
    let F0 := fiberTrace F K 0
    have hF0_len : F0.length ≥ 2 := by dsimp only [F0, K] at hge2 ⊢; omega
    have hF0_ne : F0 ≠ [] := fun hem => by rw [hem, List.length_nil] at hF0_len; omega
    have h0K : subsetMask 0 K = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
    have hM0_mem := unionAll_mem hF0_ne (fiberTrace_unionClosed hF.1.1.2.2.2 K 0)
    obtain ⟨X1, hX1_mem, hX1_ne⟩ := mem_two_ne_of_nodup (fiberTrace_nodup hF.1.1.1 K 0) hF0_len (unionAll F0)
    have hX1 := (fiberTrace_mem_iff h0K).mp hX1_mem
    have hM0 := (fiberTrace_mem_iff h0K).mp hM0_mem
    have hX1F : X1 ∈ F := by simpa using hX1.2
    have hM0F : unionAll F0 ∈ F := by simpa using hM0.2
    have h12 : strictSubsetMask X1 (unionAll F0) = true :=
      strictSubsetMask_iff.mpr ⟨hX1_ne, subset_unionAll hX1_mem⟩
    have hji_cover : ∀ x y, memBit x K = true → memBit y K = true → x ≠ y →
        ∀ z, memBit z K = true → z ≠ x → z ≠ y →
        ∃ J, JoinIrreducible F J ∧ (J &&& K) = sdiffMask K ((1 <<< x) ||| (1 <<< y)) := by
      intro x y hxK hyK hxy z hzK hzx hzy
      let Txy := sdiffMask U ((1 <<< x) ||| (1 <<< y))
      have hTxyF := topAvoid_union_mem hF hlen hle hxK hyK hxy
      have hji_eq := lem_ji_decomp (maskCard Txy) Txy hTxyF (Nat.le_refl _)
      have hzT : memBit z Txy = true := by
        dsimp only [Txy, U]
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        simp [crit_mem_U hzK, hzx, hzy]
      rw [hji_eq, memBit_unionAll, List.any_eq_true] at hzT
      rcases hzT with ⟨J, hJ, hzJ⟩
      have hJ' := List.mem_filter.mp hJ
      have hJp := (Bool.and_eq_true _ _).mp hJ'.2
      have hJji := (isJI_iff F J).mp hJp.1
      have hJsub : subsetMask J Txy = true := hJp.2
      refine ⟨J, hJji, Classical.byContradiction fun hne_k => ?_⟩
      have hJK_sub : subsetMask (J &&& K) (sdiffMask K ((1 <<< x) ||| (1 <<< y))) = true := by
        rw [subsetMask_iff]; intro w hw
        rw [memBit_and, Bool.and_eq_true] at hw
        have hwT := memBit_of_subsetMask hJsub hw.1
        dsimp only [Txy] at hwT
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hwT ⊢
        exact (Bool.and_eq_true _ _).mpr ⟨hw.2, ((Bool.and_eq_true _ _).mp hwT).2⟩
      have hex_w : ∃ w, memBit w (sdiffMask K ((1 <<< x) ||| (1 <<< y))) = true ∧ memBit w J = false :=
        Classical.byContradiction fun hnone => hne_k (subsetMask_antisymm hJK_sub (by
          rw [subsetMask_iff]; intro w hw
          have hwJ : memBit w J = true := by
            cases hb : memBit w J with
            | true => rfl
            | false => exact False.elim (hnone ⟨w, hw, hb⟩)
          rw [memBit_sdiffMask, Bool.and_eq_true] at hw
          rw [memBit_and, hwJ, hw.1]; rfl))
      rcases hex_w with ⟨w, hwD, hwJ⟩
      rw [memBit_sdiffMask, Bool.and_eq_true, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hwD
      have hwx : w ≠ x := fun h => by subst h; simp at hwD
      have hwy : w ≠ y := fun h => by subst h; simp at hwD
      have hM0_sub_T : subsetMask (unionAll F0) Txy = true := by
        rw [subsetMask_iff]; intro u hu
        have huR := memBit_of_subsetMask hM0.1 hu
        rw [memBit_sdiffMask, Bool.and_eq_true] at huR
        dsimp only [Txy, U]
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        refine (Bool.and_eq_true _ _).mpr ⟨huR.1, ?_⟩
        by_cases hux : u = x
        · subst hux; rw [hxK] at huR; simp at huR
        · by_cases huy : u = y
          · subst huy; rw [hyK] at huR; simp at huR
          · simp [hux, huy]
      have hM0_lt_MJ : strictSubsetMask (unionAll F0) (unionAll F0 ||| J) = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_or_left _ _⟩
        have hzM0 : memBit z (unionAll F0) = false := by
          cases hb : memBit z (unionAll F0) with
          | false => rfl
          | true => have := memBit_of_subsetMask hM0.1 hb; rw [memBit_sdiffMask, hzK] at this; simp at this
        have hzb := congrArg (memBit z) heq
        rw [memBit_or, hzM0, hzJ] at hzb; cases hzb
      have hMJ_lt_T : strictSubsetMask (unionAll F0 ||| J) Txy = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, or_subsetMask_iff.mpr ⟨hM0_sub_T, hJsub⟩⟩
        have hwM0 : memBit w (unionAll F0) = false := by
          cases hb : memBit w (unionAll F0) with
          | false => rfl
          | true => have := memBit_of_subsetMask hM0.1 hb; rw [memBit_sdiffMask, hwD.1] at this; simp at this
        have hwT : memBit w Txy = true := by
          dsimp only [Txy, U]
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
          simp [crit_mem_U hwD.1, hwx, hwy]
        rw [← heq, memBit_or, hwM0, hwJ] at hwT; cases hwT
      let Cx := sdiffMask U (1 <<< x)
      have hCxF := coatom_mem hF hlen hle hxK
      have hUF := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
      have hTC : strictSubsetMask Txy Cx = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_iff.mpr fun u hu => ?_⟩
        · have hyC : memBit y Cx = true := by
            dsimp only [Cx, U]; rw [memBit_sdiffMask, memBit_one_shiftLeft]
            simp [crit_mem_U hyK, hxy.symm]
          rw [← heq] at hyC; dsimp only [Txy, U] at hyC
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hyC
          simp at hyC
        · dsimp only [Txy, Cx, U] at hu ⊢
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hu
          have hu' := (Bool.and_eq_true _ _).mp hu
          rw [memBit_sdiffMask, memBit_one_shiftLeft]
          exact (Bool.and_eq_true _ _).mpr ⟨hu'.1, by by_cases hux : u = x <;> simp [hux] at hu' ⊢⟩
      have hCU : strictSubsetMask Cx U = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_iff.mpr fun u hu => by
          dsimp only [Cx, U] at hu ⊢; rw [memBit_sdiffMask] at hu; exact ((Bool.and_eq_true _ _).mp hu).1⟩
        have hxU : memBit x U = true := crit_mem_U hxK
        rw [← heq] at hxU; dsimp only [Cx] at hxU
        rw [memBit_sdiffMask, memBit_one_shiftLeft] at hxU; simp at hxU
      have hch : StrictChain [X1, unionAll F0, unionAll F0 ||| J, Txy, Cx, U] :=
        StrictChain.cons h12 (StrictChain.cons hM0_lt_MJ (StrictChain.cons hMJ_lt_T
          (StrictChain.cons hTC (StrictChain.cons hCU (StrictChain.singleton U)))))
      have hc : ∀ u ∈ [X1, unionAll F0, unionAll F0 ||| J, Txy, Cx, U], u ∈ F := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu; · exact hX1F
        rcases List.mem_cons.mp hu with rfl | hu; · exact hM0F
        rcases List.mem_cons.mp hu with rfl | hu; · exact hF.1.1.2.2.2 _ hM0F _ hJji.1
        rcases List.mem_cons.mp hu with rfl | hu; · exact hTxyF
        rcases List.mem_cons.mp hu with rfl | hu; · exact hCxF
        simp at hu; subst hu; exact hUF
      have hlen5 := hF.1.2.1 _ hc hch
      simp at hlen5
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, haK, hbK, hcK, hdK⟩ := bits_ge4 hK4
    obtain ⟨J1, hJ1ji, hJ1eq⟩ := hji_cover a b haK hbK hab c hcK hac.symm hbc.symm
    obtain ⟨J2, hJ2ji, hJ2eq⟩ := hji_cover c d hcK hdK hcd a haK hac had
    apply (lem_rho_c_ge_3 hF hlen hle).2 J1 J2 hJ1ji hJ2ji
    intro w hwK
    by_cases hwa : w = a
    · right
      have hw2 : memBit w (J2 &&& K) = true := by
        rw [hJ2eq]; dsimp only [K]
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        simp [hwK]
        simp [hwa, hac, had]
      rw [memBit_and, Bool.and_eq_true] at hw2; exact hw2.1
    · by_cases hwb : w = b
      · right
        have hw2 : memBit w (J2 &&& K) = true := by
          rw [hJ2eq]; dsimp only [K]
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
          simp [hwK]
          simp [hwb, hbc, hbd]
        rw [memBit_and, Bool.and_eq_true] at hw2; exact hw2.1
      · left
        have hw1 : memBit w (J1 &&& K) = true := by
          rw [hJ1eq]; dsimp only [K]
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
          simp [hwK, hwa, hwb]
        rw [memBit_and, Bool.and_eq_true] at hw1; exact hw1.1

theorem lem_p2_n16b {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S : Nat} (hSK : subsetMask S (critMask F t) = true) (hS5 : maskCard S = 5)
    {i j : Nat} (hne : i ≠ j) (hiS : memBit i S = true) (hjS : memBit j S = true)
    (hge2 : (fiberTrace F S (1 <<< i)).length ≥ 2) :
    (fiberTrace F S (1 <<< j)).length = 0 ∧ (fiberTrace F S ((1 <<< i) ||| (1 <<< j))).length = 0 := by
  let U := unionAll F
  let R' := sdiffMask U S
  let pi := 1 <<< i
  let pj := 1 <<< j
  let pij := pi ||| pj
  have hpiS : subsetMask pi S = true := subsetMask_iff.mpr fun z hz => by
    rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hiS
  have hpjS : subsetMask pj S = true := subsetMask_iff.mpr fun z hz => by
    rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hjS
  have hpijS : subsetMask pij S = true := or_subsetMask_iff.mpr ⟨hpiS, hpjS⟩
  have hdisj : (pi &&& pj) = 0 := by
    apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
    by_cases hzi : z = i <;> simp [hzi, hne]
  have hp3 : maskCard (sdiffMask S pij) ≥ 3 := by
    have hs := maskCard_sdiff hpijS
    rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft, hS5] at hs
    omega
  have hSU : subsetMask S U = true := subsetMask_iff.mpr fun z hz => crit_mem_U (memBit_of_subsetMask hSK hz)
  have hno : ∀ p, subsetMask p S = true → (p = pj ∨ p = pij) → (fiberTrace F S p).length = 0 := by
    intro p hpS hp_or
    exact Classical.byContradiction fun hne0 => by
      have hp_ne : fiberTrace F S p ≠ [] := fun hem => hne0 (by rw [hem, List.length_nil])
      obtain ⟨E, hE_mem⟩ : ∃ E, E ∈ fiberTrace F S p := by
        cases hL : fiberTrace F S p with | nil => exact absurd hL hp_ne | cons x _ => exact ⟨x, by simp⟩
      let Fi := fiberTrace F S pi
      have hFi_ne : Fi ≠ [] := fun hem => by dsimp only [Fi] at hem; rw [hem, List.length_nil] at hge2; omega
      have hMi_mem := unionAll_mem hFi_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S pi)
      obtain ⟨X1, hX1_mem, hX1_ne⟩ := mem_two_ne_of_nodup (fiberTrace_nodup hF.1.1.1 S pi) hge2 (unionAll Fi)
      have hX1 := (fiberTrace_mem_iff hpiS).mp hX1_mem
      have hMi := (fiberTrace_mem_iff hpiS).mp hMi_mem
      have hE := (fiberTrace_mem_iff hpS).mp hE_mem
      have hunion_eq : ((unionAll Fi ||| E) ||| pij) = ((unionAll Fi ||| pi) ||| (E ||| p)) := by
        apply mask_ext.mp; intro z
        rcases hp_or with rfl | rfl <;> dsimp only [pij] <;> simp only [memBit_or]
        · cases memBit z (unionAll Fi) <;> cases memBit z E <;> cases memBit z pi <;> cases memBit z pj <;> simp
        · cases memBit z (unionAll Fi) <;> cases memBit z E <;> cases memBit z pi <;> cases memBit z pj <;> simp
      have hunion_F : ((unionAll Fi ||| E) ||| pij) ∈ F := by
        rw [hunion_eq]; exact hF.1.1.2.2.2 _ hMi.2 _ hE.2
      have h12 : strictSubsetMask (X1 ||| pi) (unionAll Fi ||| pi) = true :=
        strict_lift_or hX1.1 hMi.1 (rprime_disjoint_S hpiS) (strictSubsetMask_iff.mpr ⟨hX1_ne, subset_unionAll hX1_mem⟩)
      have h23 : strictSubsetMask (unionAll Fi ||| pi) ((unionAll Fi ||| E) ||| pij) = true := by
        refine strictSubsetMask_iff.mpr ⟨fun heq => ?_,
          or_subsetMask_iff.mpr ⟨subsetMask_trans (subsetMask_or_left _ _) (subsetMask_or_left _ _),
            subsetMask_trans (subsetMask_or_left _ _) (subsetMask_or_right _ _)⟩⟩
        have hjMi : memBit j (unionAll Fi) = false := by
          cases hb : memBit j (unionAll Fi) with
          | false => rfl
          | true => have := memBit_of_subsetMask hMi.1 hb; rw [memBit_sdiffMask, hjS] at this; simp at this
        have hjpi : memBit j pi = false := by dsimp only [pi]; rw [memBit_one_shiftLeft]; simp [hne.symm]
        have hjpij : memBit j pij = true := by dsimp only [pij, pj]; rw [memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]; simp
        have hjb := congrArg (memBit j) heq
        rw [memBit_or, memBit_or, hjMi, hjpi, hjpij, Bool.or_true] at hjb; cases hjb
      exact extend_six_chain_false hF hlen hle hSK hpijS hp3 hX1.2 hMi.2 hunion_F h12 h23
        (rprime_or_p_sub_sdiff_diff hSU hpijS (or_subsetMask_iff.mpr ⟨hMi.1, hE.1⟩))
  exact ⟨hno pj hpjS (Or.inl rfl), hno pij hpijS (Or.inr rfl)⟩

private theorem h2_decomp {R' : Nat} {B : Family} (hnd : B.Nodup) (hne : B ≠ [])
    (huc : UnionClosed B) (hH2 : HeightAtMost B 2) (_hsub : ∀ a ∈ B, subsetMask a R' = true) :
    let T := unionAll B
    let Ds := (B.filter (· != T)).map (sdiffMask T)
    Ds.Nodup ∧ Ds.length + 1 = B.length ∧
    (∀ d ∈ Ds, d ≠ 0) ∧ (∀ d ∈ Ds, subsetMask d T = true) ∧
    (∀ d1 ∈ Ds, ∀ d2 ∈ Ds, d1 ≠ d2 → (d1 &&& d2) = 0) ∧
    (∀ d ∈ Ds, ∃ a ∈ B, subsetMask a T = true ∧ d = sdiffMask T a) := by
  intro T Ds
  have hT_mem := unionAll_mem hne huc
  have hT_sub : ∀ a ∈ B, subsetMask a T = true := fun a ha => subset_unionAll ha
  have hrest_nd : (B.filter (· != T)).Nodup := hnd.filter _
  have hrest_len : (B.filter (· != T)).length + 1 = B.length := by
    have hsp := length_filter_add_not B (· == T)
    have h1 : (B.filter (· == T)).length = 1 := by
      have hall : ∀ a ∈ B.filter (· == T), a = T := fun a ha => beq_iff_eq.mp (List.mem_filter.mp ha).2
      have hmem : T ∈ B.filter (· == T) := List.mem_filter.mpr ⟨hT_mem, by simp⟩
      have hndf := hnd.filter (· == T)
      match hL : B.filter (· == T) with
      | [] => rw [hL] at hmem; cases hmem
      | [_] => simp
      | a :: b :: _ =>
        exfalso
        have ha := hall a (by rw [hL]; simp)
        have hb := hall b (by rw [hL]; simp)
        rw [hL] at hndf; exact (List.nodup_cons.mp hndf).1 (by rw [ha, hb]; simp)
    have hf_eq : B.filter (· != T) = B.filter (fun x => !(x == T)) := List.filter_congr fun _ _ => rfl
    rw [hf_eq]; omega
  have hDs_nd : Ds.Nodup := by
    apply nodup_map_of_injOn hrest_nd
    intro a ha b hb heq
    have haB := (List.mem_filter.mp ha).1
    have hbB := (List.mem_filter.mp hb).1
    have h1 := congrArg (sdiffMask T) heq
    rw [sdiffMask_involutive (hT_sub a haB), sdiffMask_involutive (hT_sub b hbB)] at h1
    exact h1
  have hDs_0 : ∀ d ∈ Ds, d ≠ 0 := by
    intro d hd he0; rw [List.mem_map] at hd; rcases hd with ⟨a, ha, rfl⟩
    have ha' := List.mem_filter.mp ha
    have hane : a ≠ T := bne_iff_ne.mp ha'.2
    have h1 := congrArg (sdiffMask T) he0
    rw [sdiffMask_involutive (hT_sub a ha'.1)] at h1
    have hs0 : sdiffMask T 0 = T := by apply mask_ext.mp; intro z; rw [memBit_sdiffMask, memBit_zero]; simp
    exact hane (h1.trans hs0)
  have hDs_sub : ∀ d ∈ Ds, subsetMask d T = true := by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨a, _, rfl⟩
    rw [subsetMask_iff]; intro z hz; rw [memBit_sdiffMask, Bool.and_eq_true] at hz; exact hz.1
  have hDs_disj : ∀ d1 ∈ Ds, ∀ d2 ∈ Ds, d1 ≠ d2 → (d1 &&& d2) = 0 := by
    intro d1 hd1 d2 hd2 hne12
    rw [List.mem_map] at hd1 hd2
    rcases hd1 with ⟨a1, ha1, rfl⟩; rcases hd2 with ⟨a2, ha2, rfl⟩
    have ha1' := List.mem_filter.mp ha1; have ha2' := List.mem_filter.mp ha2
    have hne_a : a1 ≠ a2 := fun h => hne12 (by rw [h])
    have hor : (a1 ||| a2) = T := by
      have h1T : strictSubsetMask a1 T = true := strictSubsetMask_iff.mpr ⟨bne_iff_ne.mp ha1'.2, hT_sub a1 ha1'.1⟩
      have h2T : strictSubsetMask a2 T = true := strictSubsetMask_iff.mpr ⟨bne_iff_ne.mp ha2'.2, hT_sub a2 ha2'.1⟩
      have hnot21 : ¬ subsetMask a2 a1 = true := fun hs => by
        have hch : StrictChain [a2, a1, T] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨hne_a.symm, hs⟩) (StrictChain.cons h1T (StrictChain.singleton T))
        have hc : ∀ x ∈ [a2, a1, T], x ∈ B := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx; · exact ha2'.1
          rcases List.mem_cons.mp hx with rfl | hx; · exact ha1'.1
          simp at hx; subst hx; exact hT_mem
        have := hH2 _ hc hch; simp at this
      have h1u : strictSubsetMask a1 (a1 ||| a2) = true := strictSubsetMask_iff.mpr ⟨fun he => hnot21 (by
        rw [he]; exact subsetMask_or_right a1 a2), subsetMask_or_left _ _⟩
      exact Classical.byContradiction fun hneT => by
        have huB := huc a1 ha1'.1 a2 ha2'.1
        have hch : StrictChain [a1, a1 ||| a2, T] :=
          StrictChain.cons h1u (StrictChain.cons (strictSubsetMask_iff.mpr ⟨hneT, hT_sub _ huB⟩)
            (StrictChain.singleton T))
        have hc : ∀ x ∈ [a1, a1 ||| a2, T], x ∈ B := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx; · exact ha1'.1
          rcases List.mem_cons.mp hx with rfl | hx; · exact huB
          simp at hx; subst hx; exact hT_mem
        have := hH2 _ hc hch; simp at this
    apply mask_ext.mp; intro z
    have hz := congrArg (memBit z) hor
    simp only [memBit_and, memBit_sdiffMask, memBit_or, memBit_zero] at hz ⊢
    cases h1 : memBit z a1 <;> cases h2 : memBit z a2 <;> cases h3 : memBit z T <;>
      simp [h1, h2, h3] at hz ⊢
  refine ⟨hDs_nd, by simpa [Ds] using hrest_len, hDs_0, hDs_sub, hDs_disj, ?_⟩
  intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨a, ha, rfl⟩
  have haB := (List.mem_filter.mp ha).1
  exact ⟨a, haB, hT_sub a haB, rfl⟩

private theorem flatMap_length_eq {α : Type} (L : List α) (g : α → List Nat) :
    (L.flatMap g).length = (L.map (fun x => (g x).length)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.length_append, ih]

theorem lem_p2_n20a {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S p q : Nat} (hSK : subsetMask S (critMask F t) = true)
    (hpS : subsetMask p S = true) (hqS : subsetMask q S = true)
    (hp3 : maskCard (sdiffMask S p) ≥ 3) (hq3 : maskCard (sdiffMask S q) ≥ 3)
    (_hpne : (p ||| q) ≠ p) (_hqne : (p ||| q) ≠ q) :
    Int.ofNat (fiberTrace F S (p ||| q)).length ≥
      Int.ofNat (fiberTrace F S p).length + Int.ofNat (fiberTrace F S q).length -
        Int.ofNat (maskCard (sdiffMask (unionAll F) S)) - 1 := by
  let U := unionAll F
  let R' := sdiffMask U S
  let Fp := fiberTrace F S p
  let Fq := fiberTrace F S q
  let Fpq := fiberTrace F S (p ||| q)
  obtain ⟨hHp, hpub, _⟩ := lem_full_top_fiber_h2 hF hlen hle hSK hpS hp3
  obtain ⟨hHq, hqub, _⟩ := lem_full_top_fiber_h2 hF hlen hle hSK hqS hq3
  by_cases hp0 : Fp.length = 0
  · dsimp only [Fp, Fq, R', U] at hp0 hqub ⊢; simp only [Int.ofNat_eq_natCast]; omega
  · by_cases hq0 : Fq.length = 0
    · dsimp only [Fp, Fq, R', U] at hq0 hpub ⊢; simp only [Int.ofNat_eq_natCast]; omega
    · have hp_ne : Fp ≠ [] := fun hem => hp0 (by rw [hem, List.length_nil])
      have hq_ne : Fq ≠ [] := fun hem => hq0 (by rw [hem, List.length_nil])
      have hp_sub : ∀ a ∈ Fp, subsetMask a R' = true := fun a ha => ((fiberTrace_mem_iff hpS).mp ha).1
      have hq_sub : ∀ b ∈ Fq, subsetMask b R' = true := fun b hb => ((fiberTrace_mem_iff hqS).mp hb).1
      have hp_dec := h2_decomp (fiberTrace_nodup hF.1.1.1 S p) hp_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S p) hHp hp_sub
      have hq_dec := h2_decomp (fiberTrace_nodup hF.1.1.1 S q) hq_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S q) hHq hq_sub
      let Tp := unionAll Fp; let Tq := unionAll Fq
      let MA := sdiffMask R' Tp; let MB := sdiffMask R' Tq
      let M0 := MA &&& MB; let U' := Tp &&& Tq
      let Ds := (Fp.filter (· != Tp)).map (sdiffMask Tp)
      let Es := (Fq.filter (· != Tq)).map (sdiffMask Tq)
      let Ds_in := Ds.filter (fun d => subsetMask d U')
      let Es_in := Es.filter (fun e => subsetMask e U')
      let Ds_out := Ds.filter (fun d => !subsetMask d U')
      let Es_out := Es.filter (fun e => !subsetMask e U')
      let CD := Ds_out.map (fun d => M0 ||| (d &&& MB))
      let CE := Es_out.map (fun e => M0 ||| (e &&& MA))
      let CDE := Ds_in.flatMap (fun d => (Es_in.filter (fun e => (d &&& e) != 0)).map (fun e => M0 ||| (d &&& e)))
      have hpqS : subsetMask (p ||| q) S = true := or_subsetMask_iff.mpr ⟨hpS, hqS⟩
      have hTp_mem := unionAll_mem hp_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S p)
      have hTq_mem := unionAll_mem hq_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S q)
      have hTpR : subsetMask Tp R' = true := hp_sub Tp hTp_mem
      have hTqR : subsetMask Tq R' = true := hq_sub Tq hTq_mem
      have hbar_in : ∀ a ∈ Fp, ∀ b ∈ Fq, (sdiffMask R' a &&& sdiffMask R' b) ∈ barFamily R' Fpq := by
        intro a ha b hb
        have ha' := (fiberTrace_mem_iff hpS).mp ha
        have hb' := (fiberTrace_mem_iff hqS).mp hb
        have habF : ((a ||| b) ||| (p ||| q)) ∈ F := by
          have heq : ((a ||| b) ||| (p ||| q)) = ((a ||| p) ||| (b ||| q)) := by
            apply mask_ext.mp; intro z; simp only [memBit_or]
            cases memBit z a <;> cases memBit z b <;> cases memBit z p <;> cases memBit z q <;> rfl
          rw [heq]; exact hF.1.1.2.2.2 _ ha'.2 _ hb'.2
        have hab_mem : (a ||| b) ∈ Fpq := (fiberTrace_mem_iff hpqS).mpr ⟨or_subsetMask_iff.mpr ⟨ha'.1, hb'.1⟩, habF⟩
        refine List.mem_map.mpr ⟨a ||| b, hab_mem, ?_⟩
        apply mask_ext.mp; intro z; simp only [memBit_sdiffMask, memBit_and, memBit_or]
        cases memBit z R' <;> cases memBit z a <;> cases memBit z b <;> simp
      have hM0_sub_MA : subsetMask M0 MA = true := subsetMask_and_left _ _
      have hM0_sub_MB : subsetMask M0 MB = true := subsetMask_and_right _ _
      have hTp_disj_MA : (Tp &&& MA) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_sdiffMask]
        cases memBit z R' <;> cases memBit z Tp <;> simp
      have hTq_disj_MB : (Tq &&& MB) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_sdiffMask]
        cases memBit z R' <;> cases memBit z Tq <;> simp
      have hM0_Tp0 : (M0 &&& Tp) = 0 := by
        apply mask_ext.mp; intro z; have h1 := congrArg (memBit z) hTp_disj_MA
        rw [memBit_and, memBit_zero] at h1 ⊢
        cases hzm : memBit z M0 with
        | false => simp
        | true => rw [memBit_of_subsetMask hM0_sub_MA hzm] at h1; simp at h1; simp [h1]
      have hM0_Tq0 : (M0 &&& Tq) = 0 := by
        apply mask_ext.mp; intro z; have h1 := congrArg (memBit z) hTq_disj_MB
        rw [memBit_and, memBit_zero] at h1 ⊢
        cases hzm : memBit z M0 with
        | false => simp
        | true => rw [memBit_of_subsetMask hM0_sub_MB hzm] at h1; simp at h1; simp [h1]
      have hsub_all : ∀ x ∈ ([M0] ++ CD ++ CE ++ CDE), x ∈ barFamily R' Fpq := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hxCDE
        · rcases List.mem_append.mp hx1 with hx2 | hxCE
          · rcases List.mem_append.mp hx2 with hxM0 | hxCD
            · simp at hxM0; subst hxM0; exact hbar_in Tp hTp_mem Tq hTq_mem
            · rw [List.mem_map] at hxCD; rcases hxCD with ⟨d, hd, rfl⟩
              have hdDs := (List.mem_filter.mp hd).1
              obtain ⟨a, haFp, haTp, rfl⟩ := hp_dec.2.2.2.2.2 d hdDs
              have heq : (M0 ||| (sdiffMask Tp a &&& MB)) = (sdiffMask R' a &&& sdiffMask R' Tq) := by
                dsimp only [M0, MA, MB]; apply mask_ext.mp; intro z
                have h1 : memBit z Tp = true → memBit z R' = true := memBit_of_subsetMask hTpR
                have h2 : memBit z a = true → memBit z Tp = true := memBit_of_subsetMask haTp
                cases hR : memBit z R' <;> cases hTp : memBit z Tp <;> cases hTq : memBit z Tq <;>
                  cases ha : memBit z a <;>
                  simp only [memBit_or, memBit_and, memBit_sdiffMask, hR, hTp, hTq, ha,
                    Bool.and_true, Bool.and_false,
                    Bool.or_true, Bool.or_false,
                    Bool.not_true, Bool.not_false, Bool.false_eq_true,
                    true_implies] at h1 h2 ⊢ <;>
                  first | rfl | exact False.elim h1 | exact False.elim h2
              rw [heq]; exact hbar_in a haFp Tq hTq_mem
          · rw [List.mem_map] at hxCE; rcases hxCE with ⟨e, he, rfl⟩
            have heEs := (List.mem_filter.mp he).1
            obtain ⟨b, hbFq, hbTq, rfl⟩ := hq_dec.2.2.2.2.2 e heEs
            have heq : (M0 ||| (sdiffMask Tq b &&& MA)) = (sdiffMask R' Tp &&& sdiffMask R' b) := by
              dsimp only [M0, MA, MB]; apply mask_ext.mp; intro z
              have h1 : memBit z Tq = true → memBit z R' = true := memBit_of_subsetMask hTqR
              have h2 : memBit z b = true → memBit z Tq = true := memBit_of_subsetMask hbTq
              cases hR : memBit z R' <;> cases hTp : memBit z Tp <;> cases hTq : memBit z Tq <;>
                cases hb : memBit z b <;>
                simp only [memBit_or, memBit_and, memBit_sdiffMask, hR, hTp, hTq, hb,
                  Bool.and_true, Bool.and_false,
                  Bool.or_true, Bool.or_false,
                  Bool.not_true, Bool.not_false, Bool.false_eq_true,
                  true_implies] at h1 h2 ⊢ <;>
                first | rfl | exact False.elim h1 | exact False.elim h2
            rw [heq]; exact hbar_in Tp hTp_mem b hbFq
        · rw [List.mem_flatMap] at hxCDE; rcases hxCDE with ⟨d, hd, hx2⟩
          rw [List.mem_map] at hx2; rcases hx2 with ⟨e, he, rfl⟩
          have hd' := List.mem_filter.mp hd; have he' := List.mem_filter.mp (List.mem_filter.mp he).1
          obtain ⟨a, haFp, haTp, rfl⟩ := hp_dec.2.2.2.2.2 d hd'.1
          obtain ⟨b, hbFq, hbTq, rfl⟩ := hq_dec.2.2.2.2.2 e he'.1
          have heq : (M0 ||| (sdiffMask Tp a &&& sdiffMask Tq b)) = (sdiffMask R' a &&& sdiffMask R' b) := by
            dsimp only [M0, MA, MB, U']; apply mask_ext.mp; intro z
            have h1 : memBit z Tp = true → memBit z R' = true := memBit_of_subsetMask hTpR
            have h2 : memBit z Tq = true → memBit z R' = true := memBit_of_subsetMask hTqR
            have h3 : memBit z a = true → memBit z Tp = true := memBit_of_subsetMask haTp
            have h4 : memBit z b = true → memBit z Tq = true := memBit_of_subsetMask hbTq
            have h5 : memBit z (sdiffMask Tp a) = true → memBit z (Tp &&& Tq) = true := memBit_of_subsetMask hd'.2
            have h6 : memBit z (sdiffMask Tq b) = true → memBit z (Tp &&& Tq) = true := memBit_of_subsetMask he'.2
            cases hR : memBit z R' <;> cases hTp : memBit z Tp <;> cases hTq : memBit z Tq <;>
              cases ha : memBit z a <;> cases hb : memBit z b <;>
              simp only [memBit_or, memBit_and, memBit_sdiffMask, hR, hTp, hTq, ha, hb,
                Bool.and_true, Bool.and_false,
                Bool.or_true, Bool.or_false,
                Bool.not_true, Bool.not_false, Bool.false_eq_true,
                true_implies] at h1 h2 h3 h4 h5 h6 ⊢ <;>
              first | rfl | exact False.elim h1 | exact False.elim h2 | exact False.elim h3 |
                exact False.elim h4 | exact False.elim h5 | exact False.elim h6
          rw [heq]; exact hbar_in a haFp b hbFq
      have hCD_prop : ∀ x ∈ CD, (x &&& Tp) ≠ 0 ∧ (x &&& Tq) = 0 := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨d, hd, rfl⟩
        have hd' := List.mem_filter.mp hd
        have hdTp := hp_dec.2.2.2.1 d hd'.1
        have hd_out : (d &&& MB) ≠ 0 := by
          intro h0
          have hd_false : subsetMask d U' = false := by simpa using hd'.2
          suffices htrue : subsetMask d U' = true by rw [htrue] at hd_false; cases hd_false
          rw [subsetMask_iff]; intro z hz
          have hzt := memBit_of_subsetMask hdTp hz
          have hzR := memBit_of_subsetMask hTpR hzt
          have hzb := congrArg (memBit z) h0
          rw [memBit_and, memBit_zero, hz, memBit_sdiffMask, hzR] at hzb
          have hzTq : memBit z Tq = true := by cases hTqb : memBit z Tq <;> simp [hTqb] at hzb ⊢
          rw [memBit_and, hzt, hzTq]; rfl
        constructor
        · intro h0; apply hd_out; apply mask_ext.mp; intro z
          have h1 := congrArg (memBit z) h0; simp only [memBit_and, memBit_or, memBit_zero] at h1
          rw [memBit_and, memBit_zero]
          cases hzd : memBit z d with
          | false => simp
          | true =>
            have hzt : memBit z Tp = true := memBit_of_subsetMask hdTp hzd
            cases hzm : memBit z MB <;> simp [hzd, hzt, hzm] at h1 ⊢
        · apply mask_ext.mp; intro z; simp only [memBit_and, memBit_or, memBit_zero]
          have h1 := congrArg (memBit z) hM0_Tq0; have h2 := congrArg (memBit z) hTq_disj_MB
          rw [memBit_and, memBit_zero] at h1 h2
          cases hM0 : memBit z M0 <;>
            cases hMB : memBit z MB <;> cases hTq_b : memBit z Tq <;>
            simp [hM0, hMB, hTq_b] at h1 h2 ⊢
      have hCE_prop : ∀ x ∈ CE, (x &&& Tp) = 0 ∧ (x &&& Tq) ≠ 0 := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨e, he, rfl⟩
        have he' := List.mem_filter.mp he
        have heTq := hq_dec.2.2.2.1 e he'.1
        have he_out : (e &&& MA) ≠ 0 := by
          intro h0
          have he_false : subsetMask e U' = false := by simpa using he'.2
          suffices htrue : subsetMask e U' = true by rw [htrue] at he_false; cases he_false
          rw [subsetMask_iff]; intro z hz
          have hzt := memBit_of_subsetMask heTq hz
          have hzR := memBit_of_subsetMask hTqR hzt
          have hzb := congrArg (memBit z) h0
          rw [memBit_and, memBit_zero, hz, memBit_sdiffMask, hzR] at hzb
          have hzTp : memBit z Tp = true := by cases hTpb : memBit z Tp <;> simp [hTpb] at hzb ⊢
          rw [memBit_and, hzTp, hzt]; rfl
        constructor
        · apply mask_ext.mp; intro z; simp only [memBit_and, memBit_or, memBit_zero]
          have h1 := congrArg (memBit z) hM0_Tp0; have h2 := congrArg (memBit z) hTp_disj_MA
          rw [memBit_and, memBit_zero] at h1 h2
          cases hM0 : memBit z M0 <;>
            cases hMA : memBit z MA <;> cases hTp_b : memBit z Tp <;>
            simp [hM0, hMA, hTp_b] at h1 h2 ⊢
        · intro h0; apply he_out; apply mask_ext.mp; intro z
          have h1 := congrArg (memBit z) h0; simp only [memBit_and, memBit_or, memBit_zero] at h1
          rw [memBit_and, memBit_zero]
          cases hze : memBit z e with
          | false => simp
          | true =>
            have hzt : memBit z Tq = true := memBit_of_subsetMask heTq hze
            cases hzm : memBit z MA <;> simp [hze, hzt, hzm] at h1 ⊢
      have hCDE_prop : ∀ x ∈ CDE, (x &&& U') ≠ 0 := by
        intro x hx; rw [List.mem_flatMap] at hx; rcases hx with ⟨d, hd, hx2⟩
        rw [List.mem_map] at hx2; rcases hx2 with ⟨e, he, rfl⟩
        have hd' := List.mem_filter.mp hd; have he_f := List.mem_filter.mp he
        have he' := List.mem_filter.mp he_f.1
        have hde0 : (d &&& e) ≠ 0 := bne_iff_ne.mp he_f.2
        intro h0; apply hde0; apply mask_ext.mp; intro z
        have h1 := congrArg (memBit z) h0
        dsimp only [U'] at h1
        simp only [memBit_and, memBit_or, memBit_zero] at h1 ⊢
        have hzd : memBit z d = true → memBit z Tp = true := memBit_of_subsetMask (hp_dec.2.2.2.1 d hd'.1)
        have hze : memBit z e = true → memBit z Tq = true := memBit_of_subsetMask (hq_dec.2.2.2.1 e he'.1)
        cases hd_b : memBit z d <;> cases he_b : memBit z e <;>
          simp [hd_b, he_b] at h1 hzd hze ⊢
        simp [hzd, hze] at h1
      have hCDE_TpTq : ∀ x ∈ CDE, (x &&& Tp) ≠ 0 ∧ (x &&& Tq) ≠ 0 := by
        intro x hx
        have hU' := hCDE_prop x hx
        constructor <;> intro h0 <;> apply hU' <;> apply mask_ext.mp <;> intro z <;>
          have h1 := congrArg (memBit z) h0 <;> dsimp only [U'] at ⊢ <;>
          simp only [memBit_and, memBit_zero] at h1 ⊢ <;>
          cases hx_b : memBit z x <;> cases hTp_b : memBit z Tp <;> cases hTq_b : memBit z Tq <;>
          simp [hx_b, hTp_b, hTq_b] at h1 ⊢
      have hCD_nd : CD.Nodup := by
        apply nodup_map_of_injOn (hp_dec.1.filter _)
        intro d1 hd1 d2 hd2 heq
        exact Classical.byContradiction fun hne12 => by
          have hd1' := List.mem_filter.mp hd1; have hd2' := List.mem_filter.mp hd2
          have hdisj := hp_dec.2.2.2.2.1 d1 hd1'.1 d2 hd2'.1 hne12
          have hnz := (hCD_prop (M0 ||| (d1 &&& MB)) (List.mem_map.mpr ⟨d1, hd1, rfl⟩)).1
          apply hnz; apply mask_ext.mp; intro z
          have hz1 := congrArg (memBit z) heq; have hzd := congrArg (memBit z) hdisj
          have hzm := congrArg (memBit z) hM0_Tp0
          simp only [memBit_and, memBit_or, memBit_zero] at hz1 hzd hzm ⊢
          cases h1 : memBit z d1 <;> cases h2 : memBit z d2 <;> cases hM0 : memBit z M0 <;>
            cases hMB : memBit z MB <;> cases hTp : memBit z Tp <;>
            simp [h1, h2, hM0, hMB, hTp] at hz1 hzd hzm ⊢
      have hCE_nd : CE.Nodup := by
        apply nodup_map_of_injOn (hq_dec.1.filter _)
        intro e1 he1 e2 he2 heq
        exact Classical.byContradiction fun hne12 => by
          have he1' := List.mem_filter.mp he1; have he2' := List.mem_filter.mp he2
          have hdisj := hq_dec.2.2.2.2.1 e1 he1'.1 e2 he2'.1 hne12
          have hnz := (hCE_prop (M0 ||| (e1 &&& MA)) (List.mem_map.mpr ⟨e1, he1, rfl⟩)).2
          apply hnz; apply mask_ext.mp; intro z
          have hz1 := congrArg (memBit z) heq; have hze := congrArg (memBit z) hdisj
          have hzm := congrArg (memBit z) hM0_Tq0
          simp only [memBit_and, memBit_or, memBit_zero] at hz1 hze hzm ⊢
          cases h1 : memBit z e1 <;> cases h2 : memBit z e2 <;> cases hM0 : memBit z M0 <;>
            cases hMA : memBit z MA <;> cases hTq : memBit z Tq <;>
            simp [h1, h2, hM0, hMA, hTq] at hz1 hze hzm ⊢
      have hCDE_nd : CDE.Nodup := by
        have hpair_nd : ∀ L : List Nat, L.Nodup → (∀ d ∈ L, d ∈ Ds_in) →
            (L.flatMap (fun d => (Es_in.filter (fun e => (d &&& e) != 0)).map (fun e => M0 ||| (d &&& e)))).Nodup := by
          intro L hLnd hLsub
          induction L with
          | nil => simp
          | cons d1 rest ih =>
            have hLnd' := List.nodup_cons.mp hLnd
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ih hLnd'.2 fun x hx => hLsub x (by simp [hx]), ?_⟩
            · apply nodup_map_of_injOn ((hq_dec.1.filter _).filter _)
              intro e1 he1 e2 he2 heq
              exact Classical.byContradiction fun hne12 => by
                have he1_f := List.mem_filter.mp he1; have he2_f := List.mem_filter.mp he2
                have he1' := List.mem_filter.mp he1_f.1; have he2' := List.mem_filter.mp he2_f.1
                have hd1' := List.mem_filter.mp (hLsub d1 (by simp))
                have hdisj := hq_dec.2.2.2.2.1 e1 he1'.1 e2 he2'.1 hne12
                have hnz : (d1 &&& e1) ≠ 0 := bne_iff_ne.mp he1_f.2
                apply hnz; apply mask_ext.mp; intro z
                have hz1 := congrArg (memBit z) heq; have hze := congrArg (memBit z) hdisj
                have hzM0 : memBit z M0 = true → memBit z d1 = true → False := fun hm hd => by
                  have h1 := memBit_of_subsetMask (hp_dec.2.2.2.1 d1 hd1'.1) hd
                  have h2 := congrArg (memBit z) hM0_Tp0; rw [memBit_and, memBit_zero, hm, h1] at h2; cases h2
                simp only [memBit_and, memBit_or, memBit_zero] at hz1 hze ⊢
                cases h0 : memBit z M0 <;> cases h1 : memBit z d1 <;> cases h2 : memBit z e1 <;>
                  cases h3 : memBit z e2 <;> simp [h0, h1, h2, h3] at hz1 hze ⊢ <;>
                  exact absurd h0 (fun hh => hzM0 hh h1)
            · intro x hx1 y hx2 hxy; subst hxy
              rw [List.mem_map] at hx1; rcases hx1 with ⟨e1, he1, rfl⟩
              rw [List.mem_flatMap] at hx2; rcases hx2 with ⟨d2, hd2, hx2'⟩
              rw [List.mem_map] at hx2'; rcases hx2' with ⟨e2, he2, heq⟩
              have hd1' := List.mem_filter.mp (hLsub d1 (by simp))
              have hd2' := List.mem_filter.mp (hLsub d2 (by simp [hd2]))
              have hne12 : d1 ≠ d2 := fun h => hLnd'.1 (h ▸ hd2)
              have hdisj := hp_dec.2.2.2.2.1 d1 hd1'.1 d2 hd2'.1 hne12
              have he1_f := List.mem_filter.mp he1
              have hnz : (d1 &&& e1) ≠ 0 := bne_iff_ne.mp he1_f.2
              apply hnz; apply mask_ext.mp; intro z
              have hz1 := congrArg (memBit z) heq; have hzd := congrArg (memBit z) hdisj
              have hzM0 : memBit z M0 = true → memBit z d1 = true → False := fun hm hd => by
                have h1 := memBit_of_subsetMask (hp_dec.2.2.2.1 d1 hd1'.1) hd
                have h2 := congrArg (memBit z) hM0_Tp0; rw [memBit_and, memBit_zero, hm, h1] at h2; cases h2
              simp only [memBit_and, memBit_or, memBit_zero] at hz1 hzd ⊢
              cases h0 : memBit z M0 <;> cases h1 : memBit z d1 <;> cases h2 : memBit z e1 <;>
                cases h3 : memBit z d2 <;> cases h4 : memBit z e2 <;> simp [h0, h1, h2, h3, h4] at hz1 hzd ⊢ <;>
                exact absurd h0 (fun hh => hzM0 hh h1)
        exact hpair_nd Ds_in (hp_dec.1.filter _) (fun _ hx => hx)
      have hall_nd : ([M0] ++ CD ++ CE ++ CDE).Nodup := by
        rw [List.nodup_append]; refine ⟨?_, hCDE_nd, fun x hx1 y hx2 hxy => ?_⟩
        · rw [List.nodup_append]; refine ⟨?_, hCE_nd, fun x hx1 y hx2 hxy => ?_⟩
          · rw [List.nodup_append]; refine ⟨by simp, hCD_nd, fun x hx1 y hx2 hxy => ?_⟩
            subst hxy; simp at hx1; subst hx1; exact (hCD_prop M0 hx2).1 hM0_Tp0
          · subst hxy; rcases List.mem_append.mp hx1 with hxM0 | hxCD
            · simp at hxM0; subst hxM0; exact (hCE_prop M0 hx2).2 hM0_Tq0
            · exact (hCE_prop x hx2).2 (hCD_prop x hxCD).2
        · subst hxy; rcases List.mem_append.mp hx1 with hx1' | hxCE
          · rcases List.mem_append.mp hx1' with hxM0 | hxCD
            · simp at hxM0; subst hxM0; exact (hCDE_TpTq M0 hx2).1 hM0_Tp0
            · exact (hCDE_TpTq x hx2).2 (hCD_prop x hxCD).2
          · exact (hCDE_TpTq x hx2).1 (hCE_prop x hxCE).1
      have hlen_le := nodup_length_le_of_subset hall_nd hsub_all
      rw [barFamily_length] at hlen_le
      have hlen_sum : ([M0] ++ CD ++ CE ++ CDE).length = 1 + CD.length + CE.length + CDE.length := by
        simp [List.length_append]; omega
      have hbip := bipartite_disjoint_edges_lb Ds_in Es_in U'
        (hp_dec.1.filter _) (hq_dec.1.filter _)
        (fun d hd => hp_dec.2.2.1 d (List.mem_filter.mp hd).1)
        (fun e he => hq_dec.2.2.1 e (List.mem_filter.mp he).1)
        (fun d hd => (List.mem_filter.mp hd).2)
        (fun e he => (List.mem_filter.mp he).2)
        (fun d1 hd1 d2 hd2 => hp_dec.2.2.2.2.1 d1 (List.mem_filter.mp hd1).1 d2 (List.mem_filter.mp hd2).1)
        (fun e1 he1 e2 he2 => hq_dec.2.2.2.2.1 e1 (List.mem_filter.mp he1).1 e2 (List.mem_filter.mp he2).1)
      have hCDE_len : CDE.length =
          (Ds_in.map (fun d => (Es_in.filter (fun e => (d &&& e) != 0)).length)).sum := by
        dsimp only [CDE]; rw [flatMap_length_eq]; simp only [List.length_map]
      have hCD_len : CD.length + Ds_in.length = Ds.length := by
        dsimp only [CD, Ds_out, Ds_in]; rw [List.length_map, Nat.add_comm]; exact length_filter_add_not Ds _
      have hCE_len : CE.length + Es_in.length = Es.length := by
        dsimp only [CE, Es_out, Es_in]; rw [List.length_map, Nat.add_comm]; exact length_filter_add_not Es _
      have hU'_le : maskCard U' ≤ maskCard R' :=
        maskCard_le_of_subset (subsetMask_trans (subsetMask_and_left Tp Tq) hTpR)
      have hDs_len : Ds.length + 1 = Fp.length := hp_dec.2.1
      have hEs_len : Es.length + 1 = Fq.length := hq_dec.2.1
      dsimp only [Fpq, Fp, Fq, R', U] at hlen_le hDs_len hEs_len hU'_le ⊢
      simp only [Int.ofNat_eq_natCast]
      omega

end FranklHeight5

