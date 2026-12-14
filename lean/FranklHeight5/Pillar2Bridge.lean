import FranklHeight5.Pillar2Lemmas
import FranklHeight5.Pillar2

/-!
# Pillar 2 Bridge: `|K| = 3 ∨ |K| = 4` Extinction for Height-5 Minimal Counterexamples

Connects `MinimalCounterexample 5 F` (`F : Family`) to the algebraic extinction theorems
in `FranklHeight5.Pillar2`:
- `lem_top_fiber_h3`: `HeightAtMost (barFamily R (fiberTrace F K K)) 3` for `K = critMask F t` (`|K| ≥ 3`)
- `lem_maxAvoid_cbar_top`: canonical `maxAvoid` minimal hitting sets `cbar` for `prop_p3_n35b`
- `thm_k_eq_3_or_4`: `maskCard (critMask F t) = 3 ∨ maskCard (critMask F t) = 4`
-/

namespace FranklHeight5

/-! ## Local List, Bitmask, and Integer Helpers -/

private theorem nodup_take {α : Type} {L : List α} (hnd : L.Nodup) (n : Nat) :
    (L.take n).Nodup := by
  induction L generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.nodup_cons]
      have hnd' := List.nodup_cons.mp hnd
      refine ⟨fun ha => hnd'.1 (List.mem_of_mem_take ha), ih hnd'.2 k⟩

private theorem take_length_of_le {α : Type} {L : List α} {n : Nat} (h : n ≤ L.length) :
    (L.take n).length = n := by
  induction L generalizing n with
  | nil => simp at h; subst h; simp
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at h
      rw [List.take_succ_cons, List.length_cons, ih (by omega)]

private theorem getD_mem_of_lt {α : Type} {L : List α} {i : Nat} (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' => exact List.mem_cons_of_mem _ (ih (by simp at hi; omega))

private theorem getD_append_left {α : Type} {L1 L2 : List α} {i : Nat} (d : α)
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

private theorem exists_mem_ne_of_length_ge_2 {L : List Nat} (hnd : L.Nodup)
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

private theorem bits_ge1 {m : Nat} (h : maskCard m ≥ 1) :
    ∃ x, memBit x m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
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
      cases h : memBit z a <;> simp_all
      have := congrArg (memBit z) hm
      rw [memBit_and, memBit_zero, memBit_of_subsetMask ha h, hzm] at this; cases this
    have hb0 : memBit z b = false := by
      cases h : memBit z b <;> simp_all
      have := congrArg (memBit z) hm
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

private theorem crit_mem_U {F : Family} {t x : Nat} (hxK : memBit x (critMask F t) = true) :
    memBit x (unionAll F) = true :=
  ((memBit_critMask_iff F t x).mp hxK).1

private theorem coatom_mem {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x : Nat} (hxK : memBit x (critMask F t) = true) :
    sdiffMask (unionAll F) (1 <<< x) ∈ F := by
  have ht9 := lem_min5_t_ge_9 hF hlen
  have ⟨_, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  rw [← thm_critical_coatom hF hlen hle hxK]
  exact maxAvoid_mem hF.1.1.2.2.2 (by omega)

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

private theorem r_mem_fiberTrace_of_coatom {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S m : Nat} (hSK : subsetMask S (critMask F t) = true) (hmS : subsetMask m S = true)
    (h1 : 1 ≤ maskCard (sdiffMask S m)) (h2 : maskCard (sdiffMask S m) ≤ 2) :
    sdiffMask (unionAll F) S ∈ fiberTrace F S m := by
  let U := unionAll F
  let R' := sdiffMask U S
  rw [fiberTrace_mem_iff hmS]
  refine ⟨subsetMask_refl R', ?_⟩
  have hDsub : subsetMask (sdiffMask S m) S = true := subsetMask_sdiff_left S m
  by_cases hc1 : maskCard (sdiffMask S m) = 1
  · obtain ⟨x, hxD⟩ := bits_ge1 h1
    have hxK := memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hxD)
    have hDeq : sdiffMask S m = 1 <<< x := by
      refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
        (by rw [maskCard_one_shiftLeft, hc1])).symm
      rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
    have heq : (R' ||| m) = sdiffMask U (1 <<< x) := by
      apply mask_ext.mp; intro z
      rw [memBit_or, memBit_sdiffMask, memBit_sdiffMask, memBit_one_shiftLeft]
      by_cases hzx : z = x
      · subst hzx
        have hxS : memBit z S = true := memBit_of_subsetMask hDsub hxD
        have hxm : memBit z m = false := by
          rw [memBit_sdiffMask, Bool.and_eq_true] at hxD; simpa using hxD.2
        simp [hxS, hxm]
      · have hzD : memBit z (sdiffMask S m) = false := by
          rw [hDeq, memBit_one_shiftLeft]; simp [hzx]
        rw [memBit_sdiffMask] at hzD
        by_cases hzS : memBit z S = true
        · have hzm : memBit z m = true := by
            cases hm : memBit z m <;> simp [hzS, hm] at hzD ⊢
          dsimp only [U]
          simp [hzS, hzm, crit_mem_U (memBit_of_subsetMask hSK hzS), hzx]
        · have hzm : memBit z m = false := by
            cases hm : memBit z m with
            | false => rfl
            | true => exact absurd (memBit_of_subsetMask hmS hm) hzS
          simp [hzS, hzm, hzx]
    rw [heq]; exact coatom_mem hF hlen hle hxK
  · have hc2 : maskCard (sdiffMask S m) = 2 := by omega
    obtain ⟨x, y, hne, hxD, hyD⟩ := bits_ge2 (by omega : maskCard (sdiffMask S m) ≥ 2)
    have hxK := memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hxD)
    have hyK := memBit_of_subsetMask hSK (memBit_of_subsetMask hDsub hyD)
    have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
      apply mask_ext.mp; intro z
      rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
      by_cases hzx : z = x <;> simp [hzx, hne]
    have hDeq : sdiffMask S m = ((1 <<< x) ||| (1 <<< y)) := by
      refine (eq_of_subset_of_maskCard_eq (or_subsetMask_iff.mpr ⟨?_, ?_⟩)
        (by rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft, hc2])).symm
      · rw [subsetMask_iff]; intro z hz
        rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
      · rw [subsetMask_iff]; intro z hz
        rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hyD
    have heq : (R' ||| m) = sdiffMask U ((1 <<< x) ||| (1 <<< y)) := by
      apply mask_ext.mp; intro z
      rw [memBit_or, memBit_sdiffMask, memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
      by_cases hzx : z = x
      · subst hzx
        have hxS : memBit z S = true := memBit_of_subsetMask hDsub hxD
        have hxm : memBit z m = false := by
          rw [memBit_sdiffMask, Bool.and_eq_true] at hxD; simpa using hxD.2
        simp [hxS, hxm]
      · by_cases hzy : z = y
        · subst hzy
          have hyS : memBit z S = true := memBit_of_subsetMask hDsub hyD
          have hym : memBit z m = false := by
            rw [memBit_sdiffMask, Bool.and_eq_true] at hyD; simpa using hyD.2
          simp [hyS, hym]
        · have hzD : memBit z (sdiffMask S m) = false := by
            rw [hDeq, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]; simp [hzx, hzy]
          rw [memBit_sdiffMask] at hzD
          by_cases hzS : memBit z S = true
          · have hzm : memBit z m = true := by
              cases hm : memBit z m <;> simp [hzS, hm] at hzD ⊢
            dsimp only [U]
            simp [hzS, hzm, crit_mem_U (memBit_of_subsetMask hSK hzS), hzx, hzy]
          · have hzm : memBit z m = false := by
              cases hm : memBit z m with
              | false => rfl
              | true => exact absurd (memBit_of_subsetMask hmS hm) hzS
            simp [hzS, hzm, hzx, hzy]
    rw [heq]; exact topAvoid_union_mem hF hlen hle hxK hyK hne

private theorem extend_six_chain_false {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S p : Nat} (hSK : subsetMask S (critMask F t) = true)
    (hp3 : maskCard (sdiffMask S p) ≥ 3)
    {A1 A2 A3 : Nat}
    (hA1F : A1 ∈ F) (hA2F : A2 ∈ F) (hA3F : A3 ∈ F)
    (h12 : strictSubsetMask A1 A2 = true) (h23 : strictSubsetMask A2 A3 = true)
    (hA3sub : subsetMask A3 (sdiffMask (unionAll F) (sdiffMask S p)) = true) : False := by
  let U := unionAll F
  obtain ⟨x, y, w, hxy, hxw, hyw, hxD, hyD, hwD⟩ := bits_ge3 hp3
  have hDsub : subsetMask (sdiffMask S p) S = true := subsetMask_sdiff_left S p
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

private theorem no_two_fibers_ge2_ge1 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {S q p : Nat} (hSK : subsetMask S (critMask F t) = true)
    (hqS : subsetMask q S = true) (hpS : subsetMask p S = true)
    (hqp_ne : (q ||| p) ≠ q) (hqp3 : maskCard (sdiffMask S (q ||| p)) ≥ 3)
    (hq2 : (fiberTrace F S q).length ≥ 2) (hp1 : (fiberTrace F S p).length ≥ 1) : False := by
  let Fq := fiberTrace F S q
  let Fp := fiberTrace F S p
  let U := unionAll F
  let R' := sdiffMask U S
  have hFq_ne : Fq ≠ [] := fun hem => by dsimp only [Fq] at hem; rw [hem, List.length_nil] at hq2; omega
  have hMq_mem : unionAll Fq ∈ Fq := unionAll_mem hFq_ne (fiberTrace_unionClosed hF.1.1.2.2.2 S q)
  obtain ⟨A1, hA1_mem, hA1_ne⟩ :=
    exists_mem_ne_of_length_ge_2 (fiberTrace_nodup hF.1.1.1 S q) hq2 (unionAll Fq)
  have hA1_lt : strictSubsetMask A1 (unionAll Fq) = true :=
    strictSubsetMask_iff.mpr ⟨hA1_ne, subset_unionAll hA1_mem⟩
  obtain ⟨A3, hA3_mem⟩ : ∃ A3, A3 ∈ Fp := by
    cases hL : Fp with
    | nil => dsimp only [Fp] at hL; rw [hL] at hp1; simp at hp1
    | cons x _ => exact ⟨x, by simp⟩
  have hA1 := (fiberTrace_mem_iff hqS).mp hA1_mem
  have hMq := (fiberTrace_mem_iff hqS).mp hMq_mem
  have hA3 := (fiberTrace_mem_iff hpS).mp hA3_mem
  have hSU : subsetMask S U = true := subsetMask_iff.mpr fun z hz => crit_mem_U (memBit_of_subsetMask hSK hz)
  have hunion_eq : ((unionAll Fq ||| A3) ||| (q ||| p)) = ((unionAll Fq ||| q) ||| (A3 ||| p)) := by
    apply mask_ext.mp; intro z; simp only [memBit_or]
    cases memBit z (unionAll Fq) <;> cases memBit z A3 <;> cases memBit z q <;> cases memBit z p <;> simp
  have hunion_F : ((unionAll Fq ||| A3) ||| (q ||| p)) ∈ F := by
    rw [hunion_eq]; exact hF.1.1.2.2.2 _ hMq.2 _ hA3.2
  have h23 : strictSubsetMask (unionAll Fq ||| q) ((unionAll Fq ||| A3) ||| (q ||| p)) = true := by
    refine strictSubsetMask_iff.mpr ⟨fun heq => hqp_ne ?_,
      or_subsetMask_iff.mpr ⟨subsetMask_trans (subsetMask_or_left _ _) (subsetMask_or_left _ _),
        subsetMask_trans (subsetMask_or_left q p) (subsetMask_or_right _ _)⟩⟩
    apply mask_ext.mp; intro z
    by_cases hzp : memBit z p = true
    · have hzS := memBit_of_subsetMask hpS hzp
      have hzMq : memBit z (unionAll Fq) = false := by
        cases hm : memBit z (unionAll Fq) with
        | false => rfl
        | true =>
          have := memBit_of_subsetMask hMq.1 hm
          rw [memBit_sdiffMask, hzS] at this; simp at this
      have hz_lhs := congrArg (memBit z) heq
      rw [memBit_or, memBit_or, memBit_or, hzMq, memBit_or, hzp, Bool.or_true, Bool.or_true,
        Bool.false_or] at hz_lhs
      rw [memBit_or, hzp, Bool.or_true]; exact hz_lhs.symm
    · simp only [Bool.not_eq_true] at hzp
      rw [memBit_or, hzp, Bool.or_false]
  have hA3_union_sub : subsetMask (unionAll Fq ||| A3) R' = true :=
    or_subsetMask_iff.mpr ⟨hMq.1, hA3.1⟩
  exact extend_six_chain_false hF hlen hle hSK hqp3 hA1.2 hMq.2 hunion_F
    (strict_lift_or hA1.1 hMq.1 (rprime_disjoint_S hqS) hA1_lt) h23
    (rprime_or_p_sub_sdiff_diff hSU (or_subsetMask_iff.mpr ⟨hqS, hpS⟩) hA3_union_sub)

/-! ## Exported Theorem 1: Top-Fiber Height `≤ 3` -/

/-- For `K = critMask F t` with `maskCard K ≥ 3`, the top-fiber bar family
    `barFamily (U \ K) (fiberTrace F K K)` has height at most `3`. -/
theorem lem_top_fiber_h3 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K : Nat} (hK : K = critMask F t) (hK3 : maskCard K ≥ 3) :
    HeightAtMost (barFamily (sdiffMask (unionAll F) K) (fiberTrace F K K)) 3 := by
  let U := unionAll F
  let R := sdiffMask U K
  apply bar_height_le_of_height_le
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
          have hKK : subsetMask K K = true := subsetMask_refl K
          have ha1 := (fiberTrace_mem_iff hKK).mp (hc a1 (by simp))
          have ha2 := (fiberTrace_mem_iff hKK).mp (hc a2 (by simp))
          have ha3 := (fiberTrace_mem_iff hKK).mp (hc a3 (by simp))
          have ha4 := (fiberTrace_mem_iff hKK).mp (hc a4 (by simp))
          have hdisj : (R &&& K) = 0 := and_sdiffMask_right U K
          have hl12 := strict_lift_or ha1.1 ha2.1 hdisj h12
          have hl23 := strict_lift_or ha2.1 ha3.1 hdisj h23
          have hl34 := strict_lift_or ha3.1 ha4.1 hdisj h34
          let X1 := a1 ||| K
          have hX1F : X1 ∈ F := ha1.2
          have hKX1 : subsetMask K X1 = true := subsetMask_or_right a1 K
          obtain ⟨x1, hx1K⟩ := bits_ge1 (by omega : maskCard K ≥ 1)
          have hx1X1 : memBit x1 X1 = true := memBit_of_subsetMask hKX1 hx1K
          have hdecomp := lem_ji_decomp (maskCard X1) X1 hX1F (Nat.le_refl _)
          rw [hdecomp, memBit_unionAll, List.any_eq_true] at hx1X1
          rcases hx1X1 with ⟨J1, hJ1_mem, hx1J1⟩
          have hJ1' := List.mem_filter.mp hJ1_mem
          have hJ1p := (Bool.and_eq_true _ _).mp hJ1'.2
          have hJ1_ji : JoinIrreducible F J1 := (isJI_iff F J1).mp hJ1p.1
          have hJ1_sub : subsetMask J1 X1 = true := hJ1p.2
          have hrho := lem_rho_c_ge_3 hF hlen hle
          have hnot_cov1 : ¬ subsetMask K J1 = true := by
            rw [hK]; exact hrho.1 J1 hJ1_ji
          have hx2_ex : ∃ x2, memBit x2 K = true ∧ memBit x2 J1 = false :=
            Classical.byContradiction fun hnone => hnot_cov1 (subsetMask_iff.mpr fun z hz => by
              cases hb : memBit z J1 with
              | true => rfl
              | false => exact False.elim (hnone ⟨z, hz, hb⟩))
          rcases hx2_ex with ⟨x2, hx2K, hx2J1⟩
          have hx2X1 : memBit x2 X1 = true := memBit_of_subsetMask hKX1 hx2K
          rw [hdecomp, memBit_unionAll, List.any_eq_true] at hx2X1
          rcases hx2X1 with ⟨J2, hJ2_mem, hx2J2⟩
          have hJ2' := List.mem_filter.mp hJ2_mem
          have hJ2p := (Bool.and_eq_true _ _).mp hJ2'.2
          have hJ2_ji : JoinIrreducible F J2 := (isJI_iff F J2).mp hJ2p.1
          have hJ2_sub : subsetMask J2 X1 = true := hJ2p.2
          have hJ1_lt_J12 : strictSubsetMask J1 (J1 ||| J2) = true := by
            refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, subsetMask_or_left J1 J2⟩
            have hbit := congrArg (memBit x2) heq
            rw [memBit_or, hx2J1, hx2J2] at hbit; cases hbit
          have hJ12_lt_X1 : strictSubsetMask (J1 ||| J2) X1 = true := by
            refine strictSubsetMask_iff.mpr ⟨fun heq => ?_, or_subsetMask_iff.mpr ⟨hJ1_sub, hJ2_sub⟩⟩
            have hcov : ∀ z, memBit z (critMask F t) = true → memBit z J1 = true ∨ memBit z J2 = true := by
              intro z hz
              rw [← hK] at hz
              have hzX1 : memBit z X1 = true := memBit_of_subsetMask hKX1 hz
              rw [← heq, memBit_or, Bool.or_eq_true] at hzX1
              exact hzX1
            exact hrho.2 J1 J2 hJ1_ji hJ2_ji hcov
          have hJ12F : (J1 ||| J2) ∈ F := hF.1.1.2.2.2 _ hJ1'.1 _ hJ2'.1
          have hch6 : StrictChain [J1, J1 ||| J2, X1, a2 ||| K, a3 ||| K, a4 ||| K] :=
            StrictChain.cons hJ1_lt_J12 (StrictChain.cons hJ12_lt_X1
              (StrictChain.cons hl12 (StrictChain.cons hl23 (StrictChain.cons hl34
                (StrictChain.singleton (a4 ||| K))))))
          have hc6 : ∀ z ∈ [J1, J1 ||| J2, X1, a2 ||| K, a3 ||| K, a4 ||| K], z ∈ F := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz; · exact hJ1'.1
            rcases List.mem_cons.mp hz with rfl | hz; · exact hJ12F
            rcases List.mem_cons.mp hz with rfl | hz; · exact hX1F
            rcases List.mem_cons.mp hz with rfl | hz; · exact ha2.2
            rcases List.mem_cons.mp hz with rfl | hz; · exact ha3.2
            simp at hz; subst hz; exact ha4.2
          have hlen6 := hF.1.2.1 _ hc6 hch6
          simp at hlen6

/-! ## Exported Theorem 2: Canonical `maxAvoid` Hitting Sets for `prop_p3_n35b` -/

/-- Canonical minimal hitting sets `cbar u := R \ (maxAvoid F u \ K)` in the top-fiber bar
    family `barFamily R (fiberTrace F K K)` when `R = unionAll F \ K` and `K ⊆ critMask F t`. -/
theorem lem_maxAvoid_cbar_top {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {K : Nat} (hSK : subsetMask K (critMask F t) = true) :
    let R := sdiffMask (unionAll F) K
    let A := barFamily R (fiberTrace F K K)
    let cbar := fun u => sdiffMask R (sdiffMask (maxAvoid F u) K)
    0 ∈ A ∧
    (∀ u, memBit u R = true → cbar u ∈ A) ∧
    (∀ u, memBit u R = true → memBit u (cbar u) = true) ∧
    (∀ u D, memBit u R = true → D ∈ A → memBit u D = true → subsetMask (cbar u) D = true) ∧
    (∀ u v, memBit u R = true → memBit v R = true → cbar u = cbar v → u = v) := by
  intro R A cbar
  have ht9 := lem_min5_t_ge_9 hF hlen
  have hK_max : ∀ u, memBit u R = true → subsetMask K (maxAvoid F u) = true := by
    intro u huR
    rw [memBit_sdiffMask, Bool.and_eq_true] at huR
    have huU : memBit u (unionAll F) = true := huR.1
    have huK : memBit u K = false := by simpa using huR.2
    rw [subsetMask_iff]; intro x hxK
    have hxC := memBit_of_subsetMask hSK hxK
    have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxC
    have hne : x ≠ u := fun heq => by subst heq; rw [hxK] at huK; cases huK
    exact crit_mem_maxAvoid hF hle hlen hxU huU hfx hne
  have hB_sub : ∀ u, memBit u R = true → subsetMask (sdiffMask (maxAvoid F u) K) R = true := by
    intro u _
    rw [subsetMask_iff]; intro z hz
    rw [memBit_sdiffMask, Bool.and_eq_true] at hz
    have hzu := memBit_of_subsetMask (subset_unionAll (maxAvoid_mem hF.1.1.2.2.2 (by have := hle u; omega))) hz.1
    rw [memBit_sdiffMask, Bool.and_eq_true]
    exact ⟨hzu, hz.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hR_mem : R ∈ fiberTrace F K K := by
      rw [fiberTrace_mem_iff (subsetMask_refl K)]
      refine ⟨subsetMask_refl R, ?_⟩
      have hSU : subsetMask K (unionAll F) = true :=
        subsetMask_iff.mpr fun z hz => crit_mem_U (memBit_of_subsetMask hSK hz)
      rw [Nat.or_comm, or_sdiffMask_of_subset hSU]
      exact unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
    have h0eq : sdiffMask R R = 0 := by
      apply mask_ext.mp; intro z; rw [memBit_sdiffMask, memBit_zero]; cases memBit z R <;> rfl
    rw [← h0eq]
    exact List.mem_map.mpr ⟨R, hR_mem, rfl⟩
  · intro u huR
    have hB_mem : sdiffMask (maxAvoid F u) K ∈ fiberTrace F K K := by
      rw [fiberTrace_mem_iff (subsetMask_refl K)]
      refine ⟨hB_sub u huR, ?_⟩
      rw [Nat.or_comm, or_sdiffMask_of_subset (hK_max u huR)]
      exact maxAvoid_mem hF.1.1.2.2.2 (by have := hle u; omega)
    exact List.mem_map.mpr ⟨sdiffMask (maxAvoid F u) K, hB_mem, rfl⟩
  · intro u huR
    dsimp only [cbar]
    rw [memBit_sdiffMask, Bool.and_eq_true]
    refine ⟨huR, ?_⟩
    have huv := maxAvoid_avoid F u
    rw [memBit_sdiffMask, huv]; rfl
  · intro u D huR hDA huD
    unfold A barFamily at hDA
    rw [List.mem_map] at hDA
    rcases hDA with ⟨B, hB, rfl⟩
    have hB' := (fiberTrace_mem_iff (subsetMask_refl K)).mp hB
    rw [memBit_sdiffMask, Bool.and_eq_true] at huD
    have huB : memBit u B = false := by simpa using huD.2
    have huK : memBit u K = false := by
      rw [memBit_sdiffMask, Bool.and_eq_true] at huR; simpa using huR.2
    have huBK : memBit u (B ||| K) = false := by rw [memBit_or, huB, huK]; rfl
    have hBK_sub : subsetMask (B ||| K) (maxAvoid F u) = true := subset_maxAvoid hB'.2 huBK
    have hB_le : subsetMask B (sdiffMask (maxAvoid F u) K) = true := by
      rw [subsetMask_iff]; intro z hzB
      have hzR := memBit_of_subsetMask hB'.1 hzB
      rw [memBit_sdiffMask, Bool.and_eq_true] at hzR
      rw [memBit_sdiffMask, Bool.and_eq_true]
      exact ⟨memBit_of_subsetMask hBK_sub (by rw [memBit_or, hzB]; rfl), hzR.2⟩
    rw [subsetMask_iff]; intro z hz
    dsimp only [cbar] at hz
    rw [memBit_sdiffMask, Bool.and_eq_true] at hz
    rw [memBit_sdiffMask, Bool.and_eq_true]
    refine ⟨hz.1, ?_⟩
    cases hzB : memBit z B with
    | false => rfl
    | true =>
      have := memBit_of_subsetMask hB_le hzB
      rw [this] at hz; simp at hz
  · intro u v huR hvR heq
    have hBu_eq_Bv : sdiffMask (maxAvoid F u) K = sdiffMask (maxAvoid F v) K := by
      have hc := congrArg (sdiffMask R) heq
      dsimp only [cbar] at hc
      rwa [sdiffMask_involutive (hB_sub u huR), sdiffMask_involutive (hB_sub v hvR)] at hc
    have hmax_eq : maxAvoid F u = maxAvoid F v := by
      rw [← or_sdiffMask_of_subset (hK_max u huR), ← or_sdiffMask_of_subset (hK_max v hvR), hBu_eq_Bv]
    rw [memBit_sdiffMask, Bool.and_eq_true] at huR hvR
    exact Classical.byContradiction fun hne =>
      maxAvoid_ne_of_ne hF huR.1 hvR.1 hne hmax_eq

/-! ## Balance and Weight-Partition Helpers for `thm_k_eq_3_or_4` -/

private theorem sum_range_indicator_int (N k : Nat) (hk : k < N) (p : Nat → Bool) :
    ((List.range N).map (fun m => if p m && (k == m) then (1 : Int) else 0)).sum =
    if p k then 1 else 0 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases heq : k = n
    · subst heq
      have hzero : ((List.range k).map (fun m => if p m && (k == m) then (1 : Int) else 0)).sum = 0 := by
        calc ((List.range k).map (fun m => if p m && (k == m) then (1 : Int) else 0)).sum
            = ((List.range k).map (fun _ => (0 : Int))).sum := by
              apply listSum_map_congr; intro m hm
              have hlt := List.mem_range.mp hm
              have hne : (k == m) = false := by simp [beq_eq_false_iff_ne]; omega
              simp [hne]
          _ = 0 := listSum_map_zero _
      rw [hzero]; simp
    · have hne : (k == n) = false := by simp [beq_eq_false_iff_ne]; exact heq
      rw [ih (by omega), hne]; simp

private theorem sum_range_filter_mask_int (L : List Nat) (S N : Nat)
    (hN : ∀ A ∈ L, (A &&& S) < N) (p : Nat → Bool) :
    ((List.range N).map (fun m =>
      if p m then Int.ofNat (L.filter (fun A => (A &&& S) == m)).length else 0)).sum =
    Int.ofNat (L.filter (fun A => p (A &&& S))).length := by
  induction L with
  | nil =>
    calc ((List.range N).map (fun m =>
          if p m then Int.ofNat (List.filter (fun A => (A &&& S) == m) []).length else 0)).sum
        = ((List.range N).map (fun _ => (0 : Int))).sum := by
          apply listSum_map_congr; intro m _; simp
      _ = Int.ofNat ([] : List Nat).length := listSum_map_zero _
  | cons A rest ih =>
    have hN_rest : ∀ X ∈ rest, (X &&& S) < N := fun X hX => hN X (by simp [hX])
    have hA_lt := hN A (by simp)
    have hsplit :
        ((List.range N).map (fun m =>
          if p m then Int.ofNat (((A :: rest).filter (fun X => (X &&& S) == m)).length) else 0)).sum =
        ((List.range N).map (fun m => if p m && ((A &&& S) == m) then (1 : Int) else 0)).sum +
        ((List.range N).map (fun m =>
          if p m then Int.ofNat ((rest.filter (fun X => (X &&& S) == m)).length) else 0)).sum := by
      rw [listSum_map_add]
      apply listSum_map_congr; intro m _
      simp only [List.filter_cons]
      cases hpm : p m <;> cases hAm : ((A &&& S) == m) <;> simp <;> omega
    rw [hsplit, sum_range_indicator_int N (A &&& S) hA_lt p, ih hN_rest]
    simp only [List.filter_cons]
    cases p (A &&& S) <;> simp <;> omega

private theorem bal_eq_zero_of_crit {F : Family} {t S N i : Nat}
    (hlen : F.length = 2 * t) (hfc : freq F i = t)
    (hiS : memBit i S = true) (hN : ∀ A ∈ F, (A &&& S) < N) :
    ((List.range N).map (fun m =>
      let z := Int.ofNat (fiberTrace F S m).length
      if m.testBit i then z else -z)).sum = 0 := by
  have hsplit :
      ((List.range N).map (fun m =>
        let z := Int.ofNat (fiberTrace F S m).length
        if m.testBit i then z else -z)).sum =
      ((List.range N).map (fun m =>
        if m.testBit i then Int.ofNat (F.filter (fun A => (A &&& S) == m)).length else 0)).sum +
      (-1 : Int) * ((List.range N).map (fun m =>
        if !m.testBit i then Int.ofNat (F.filter (fun A => (A &&& S) == m)).length else 0)).sum := by
    rw [listSum_map_smul, listSum_map_add]
    apply listSum_map_congr; intro m _
    simp only [fiberTrace, List.length_map]
    cases m.testBit i <;> simp <;> omega
  rw [hsplit, sum_range_filter_mask_int F S N hN (fun m => m.testBit i),
      sum_range_filter_mask_int F S N hN (fun m => !m.testBit i)]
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
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem range64_props :
    (List.range 64).all (fun m =>
      subsetMask m 63 &&
      (maskCard (sdiffMask 63 m) == 6 - pop6 m) &&
      (pop6 m <= 6)) = true := by
  decide

private theorem range32_props :
    (List.range 32).all (fun m =>
      subsetMask m 31 &&
      (maskCard (sdiffMask 31 m) == 5 - pop5 m) &&
      (pop5 m <= 5)) = true := by
  decide

private theorem w6_masks_lt64 :
    (w6Masks 1).all (· < 64) && (w6Masks 2).all (· < 64) := by
  decide

private theorem w5_masks_props :
    (w5Masks 1).length = 5 ∧ (w5Masks 2).length = 10 ∧
    (w5Masks 3).length = 10 ∧ (w5Masks 4).length = 5 ∧
    (w5Masks 1).all (fun m => m < 32 && pop5 m == 1) = true ∧
    (w5Masks 2).all (fun m => m < 32 && pop5 m == 2) = true ∧
    (w5Masks 3).all (fun m => m < 32 && pop5 m == 3) = true ∧
    (w5Masks 4).all (fun m => m < 32 && pop5 m == 4) = true := by
  decide

private theorem overlapPairs30_props :
    overlapPairs30.all (fun pq =>
      pq.1 < 32 && pq.2 < 32 && (pq.1 ||| pq.2) < 32 &&
      pop5 pq.1 == 2 && pop5 pq.2 == 2 &&
      ((pq.1 ||| pq.2) != pq.1) && ((pq.1 ||| pq.2) != pq.2)) = true := by
  decide

private theorem range32_partition_check :
    (List.range 32).all (fun m =>
      ((if m == 0 then (1 : Int) else 0) +
       (if pop5 m == 1 then 1 else 0) +
       (if pop5 m == 2 then 1 else 0) +
       (if pop5 m == 3 then 1 else 0) +
       (if pop5 m == 4 then 1 else 0) +
       (if m == 31 then 1 else 0)) == 1) = true := by
  decide

private theorem sum_range32_eq_weights (f : Nat → Int) :
    ((List.range 32).map f).sum =
      f 0 + ((w5Masks 1).map f).sum + ((w5Masks 2).map f).sum +
      ((w5Masks 3).map f).sum + ((w5Masks 4).map f).sum + f 31 := by
  have hz0 : ((List.range 32).map (fun m => if m == 0 then f m else 0)).sum = f 0 := by
    have hsplit := listSum_filter_eq (List.range 32) (fun m => m == 0) f
    have hfil : (List.range 32).filter (fun m => m == 0) = [0] := by decide
    rw [← hsplit, hfil]; simp
  have hz31 : ((List.range 32).map (fun m => if m == 31 then f m else 0)).sum = f 31 := by
    have hsplit := listSum_filter_eq (List.range 32) (fun m => m == 31) f
    have hfil : (List.range 32).filter (fun m => m == 31) = [31] := by decide
    rw [← hsplit, hfil]; simp
  rw [← hz0, ← hz31]
  unfold w5Masks
  repeat rw [listSum_filter_eq]
  repeat rw [listSum_map_add]
  symm
  apply listSum_map_congr
  intro m hm
  have hc := (List.all_eq_true.mp range32_partition_check) m hm
  rw [beq_iff_eq] at hc
  cases h0 : m == 0 <;> cases h1 : pop5 m == 1 <;> cases h2 : pop5 m == 2 <;>
    cases h3 : pop5 m == 3 <;> cases h4 : pop5 m == 4 <;> cases h31 : m == 31 <;>
    simp [h0, h1, h2, h3, h4, h31] at hc ⊢ <;> omega

private theorem contains_iff_mem_nat (L : List Nat) (x : Nat) :
    L.contains x = true ↔ x ∈ L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

private theorem nodup_append_of_disjoint {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hd : ∀ x ∈ L1, x ∉ L2) : (L1 ++ L2).Nodup := by
  induction L1 with
  | nil => simpa using h2
  | cons a t ih =>
    have ha := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    refine ⟨⟨ha.1, hd a (by simp)⟩, ih ha.2 (fun x hx => hd x (by simp [hx]))⟩

private theorem relabel_crit_setup {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {Slist : List Nat} (hnd_S : Slist.Nodup)
    (hS_crit : ∀ x ∈ Slist, memBit x (critMask F t) = true) :
    let rest := (maskElems (unionAll F)).filter (fun x => !Slist.contains x)
    let coords := Slist ++ rest
    let F' := relabelFamily coords F
    MinimalCounterexample 5 F' ∧ F'.length = 2 * t ∧ (∀ i, freq F' i ≤ t) ∧
    (∀ j, memBit j (unionAll F') = true ↔ j < coords.length) ∧
    (∀ j < Slist.length, memBit j (critMask F' t) = true) ∧
    (∀ j ≥ Slist.length, j < coords.length → memBit j (critMask F' t) = memBit (rest.getD (j - Slist.length) 0) (critMask F t)) ∧
    (∀ j ≥ coords.length, memBit j (critMask F' t) = false) := by
  intro rest coords F'
  have hnd_rest : rest.Nodup := (maskElems_nodup (unionAll F)).filter _
  have hnd_c : coords.Nodup := nodup_append_of_disjoint hnd_S hnd_rest fun x hx hmem => by
    have h1 := (List.mem_filter.mp hmem).2
    have h2 : Slist.contains x = true := (contains_iff_mem_nat Slist x).mpr hx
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
          | true => exact absurd ((contains_iff_mem_nat Slist x).mp hb) hmem
        exact List.mem_append_right Slist (List.mem_filter.mpr ⟨hxm, hnot⟩)
    · intro hxc
      rcases List.mem_append.mp hxc with hxs | hxr
      · exact crit_mem_U (hS_crit x hxs)
      · exact mem_maskElems.mp (List.mem_filter.mp hxr).1
  obtain ⟨hmin', hlen', hle', hU'_iff, _, _, hcrit_lt, hcrit_ge⟩ :=
    relabel_minimalCounterexample hF hlen hle hnd_c hcov
  refine ⟨hmin', hlen', hle', hU'_iff, ?_, ?_, hcrit_ge⟩
  · intro j hj
    have hjc : j < coords.length := by dsimp [coords]; rw [List.length_append]; omega
    rw [hcrit_lt j hjc, getD_append_left 0 hj]
    exact hS_crit _ (getD_mem_of_lt 0 hj)
  · intro j hj1 hj2
    rw [hcrit_lt j hj2]
    have hget : coords.getD j 0 = rest.getD (j - Slist.length) 0 := by
      dsimp only [coords]
      have haux : ∀ (L1 L2 : List Nat) (k : Nat), L1.length ≤ k →
          (L1 ++ L2).getD k 0 = L2.getD (k - L1.length) 0 := by
        intro L1 L2 k hk
        induction L1 generalizing k with
        | nil => simp
        | cons a l1 ih =>
          cases k with
          | zero => simp at hk
          | succ k' =>
            simp only [List.length_cons] at hk
            simpa [List.cons_append, Nat.succ_sub_succ] using ih k' (by omega)
      exact haux Slist rest j hj1
    rw [hget]

/-! ## Exported Theorem 3: `|K| = 3 ∨ |K| = 4` Extinction -/

/-- No height-5 minimal counterexample can have `|critMask F t| ≥ 5`: combining
    Proposition 4.1 (`|K| ≥ 6`) and Theorem 4.2 (`|K| = 5`) leaves only `|K| ∈ {3, 4}`. -/
theorem thm_k_eq_3_or_4 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t) :
    maskCard (critMask F t) = 3 ∨ maskCard (critMask F t) = 4 := by
  obtain ⟨t0, _, hlen0, _, hK3_0⟩ := lem_even_and_critical_three hF
  have ht_eq : t0 = t := by omega
  rw [ht_eq] at hK3_0
  apply Classical.byContradiction; intro hnot
  have hK5 : maskCard (critMask F t) ≥ 5 := by omega
  by_cases hK6 : maskCard (critMask F t) ≥ 6
  · -- Case |K| ≥ 6 (Proposition 4.1)
    let K := critMask F t
    let S6 := (maskElems K).take 6
    have hS6_nd : S6.Nodup := nodup_take (maskElems_nodup K) 6
    have hS6_len : S6.length = 6 := take_length_of_le (by unfold maskCard at hK6; exact hK6)
    have hS6_crit : ∀ x ∈ S6, memBit x K = true := fun x hx =>
      mem_maskElems.mp (List.mem_of_mem_take hx)
    obtain ⟨hF', hlen', hle', hU'_iff, hcrit_lt, _, _⟩ :=
      relabel_crit_setup hF hlen hle hS6_nd hS6_crit
    let F' := relabelFamily (S6 ++ (maskElems (unionAll F)).filter (fun x => !S6.contains x)) F
    change MinimalCounterexample 5 F' at hF'
    change F'.length = 2 * t at hlen'
    change ∀ i, freq F' i ≤ t at hle'
    change ∀ j, memBit j (unionAll F') = true ↔ j < _ at hU'_iff
    let S := (63 : Nat)
    let R' := sdiffMask (unionAll F') S
    let rp := Int.ofNat (maskCard R')
    let zf : Nat → Int := fun m => if m < 64 then Int.ofNat (fiberTrace F' S m).length else 0
    have hS_crit : subsetMask S (critMask F' t) = true := by
      rw [subsetMask_iff]; intro j hj
      have hj6 : j < 6 := by
        apply Classical.byContradiction; intro hge
        have hfalse : memBit j 63 = false := by
          by_cases hj64 : j < 64
          · have hchk : (List.range 64).all (fun x => if 6 ≤ x then !memBit x 63 else true) = true := by decide
            have hx := (List.all_eq_true.mp hchk) j (List.mem_range.mpr hj64)
            have h6 : 6 ≤ j := by omega
            simp [h6] at hx; exact hx
          · exact testBit_false_of_ge (by omega : (63 : Nat) ≤ j)
        rw [hfalse] at hj; cases hj
      exact hcrit_lt j (by rw [hS6_len]; exact hj6)
    have hA_lt64 : ∀ A ∈ F', (A &&& S) < 64 := fun A _ =>
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide : S < 64)
    have hbal : ∀ i, i < 6 → bal6 zf i = 0 := by
      intro i hi
      have hiS : memBit i S = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hfc : freq F' i = t := ((memBit_critMask_iff F' t i).mp (memBit_of_subsetMask hS_crit hiS)).2
      have hb := bal_eq_zero_of_crit hlen' hfc hiS hA_lt64
      unfold bal6
      have hcongr : ((List.range 64).map (fun m => if m.testBit i then zf m else -zf m)).sum =
          ((List.range 64).map (fun m =>
            let z := Int.ofNat (fiberTrace F' S m).length
            if m.testBit i then z else -z)).sum := by
        apply listSum_map_congr; intro m hm
        have hm64 := List.mem_range.mp hm
        dsimp only [zf]; simp [hm64]
      rw [hcongr]; exact hb
    have hz_eq : ∀ m, m < 64 → zf m = Int.ofNat (fiberTrace F' S m).length := fun m hm => by
      dsimp only [zf]; simp [hm]
    have htop : zf 63 ≥ rp + 1 := by
      rw [hz_eq 63 (by decide)]
      have hlb := lem_full_top_top_lb hF' hlen' hle' hS_crit
      dsimp only [rp, R', S] at *
      simp only [Int.ofNat_eq_natCast] at *; omega
    have hw45 : ∀ m, m < 64 → pop6 m = 4 ∨ pop6 m = 5 → zf m ≥ 1 := by
      intro m hm hpop
      rw [hz_eq m hm]
      have hp := (List.all_eq_true.mp range64_props) m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      have hmS : subsetMask m S = true := hp.1.1
      have hcard : maskCard (sdiffMask S m) = 6 - pop6 m := hp.1.2
      have h1 : 1 ≤ maskCard (sdiffMask S m) := by rcases hpop with h | h <;> omega
      have h2 : maskCard (sdiffMask S m) ≤ 2 := by rcases hpop with h | h <;> omega
      have hge := lem_full_top_coatom_mem hF' hlen' hle' hS_crit hmS h1 h2
      simp only [Int.ofNat_eq_natCast]; omega
    have hz0_r0 : rp = 0 → zf 0 = 0 := by
      intro hr0
      rw [hz_eq 0 (by decide)]
      have hR0 : R' = 0 := by
        have hmc : maskCard R' = 0 := by
          dsimp only [rp] at hr0; simp only [Int.ofNat_eq_natCast] at hr0; omega
        exact Classical.byContradiction fun hne => by
          have := maskCard_pos_iff.mpr hne; omega
      have h0S : subsetMask 0 S = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
      have h0 := (lem_full_top_fiber_h2 hF' hlen' hle' hS_crit h0S (by decide)).2.2 hR0
      simp only [Int.ofNat_eq_natCast]; omega
    have hz0_ub : zf 0 ≤ rp + 1 := by
      rw [hz_eq 0 (by decide)]
      have h0S : subsetMask 0 S = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
      have hub := (lem_full_top_fiber_h2 hF' hlen' hle' hS_crit h0S (by decide)).2.1
      dsimp only [rp, R', S] at *; simp only [Int.ofNat_eq_natCast] at *; omega
    have hw12_ub : ∀ m, m < 64 → pop6 m = 1 ∨ pop6 m = 2 → zf m ≤ rp + 1 := by
      intro m hm hpop
      rw [hz_eq m hm]
      have hp := (List.all_eq_true.mp range64_props) m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      have hmS : subsetMask m S = true := hp.1.1
      have hcard : maskCard (sdiffMask S m) = 6 - pop6 m := hp.1.2
      have h3 : maskCard (sdiffMask S m) ≥ 3 := by rcases hpop with h | h <;> omega
      have hub := (lem_full_top_fiber_h2 hF' hlen' hle' hS_crit hmS h3).2.1
      dsimp only [rp, R', S] at *; simp only [Int.ofNat_eq_natCast] at *; omega
    have h6_z0 : zf 0 ≥ 2 → ∀ m, m < 64 → pop6 m = 1 ∨ pop6 m = 2 → zf m = 0 := by
      intro hz0 m hm hpop
      rw [hz_eq 0 (by decide)] at hz0
      rw [hz_eq m hm]
      have hp := (List.all_eq_true.mp range64_props) m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      have hmS : subsetMask m S = true := hp.1.1
      have h0S : subsetMask 0 S = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
      have hcard : maskCard (sdiffMask S m) = 6 - pop6 m := hp.1.2
      have hne0 : (0 ||| m) ≠ 0 := by
        intro heq; simp only [Nat.zero_or] at heq; subst heq; rcases hpop with h | h <;> simp [pop6] at h
      have h3 : maskCard (sdiffMask S (0 ||| m)) ≥ 3 := by
        simp only [Nat.zero_or]; rcases hpop with h | h <;> omega
      exact Classical.byContradiction fun hnz => by
        simp only [Int.ofNat_eq_natCast] at hz0 hnz
        exact no_two_fibers_ge2_ge1 hF' hlen' hle' hS_crit h0S hmS hne0 h3 (by omega) (by omega)
    have h6_w1 : ∀ i, i < 6 → zf (1 <<< i) ≥ 2 →
        (∀ j, j < 6 → j ≠ i → zf (1 <<< j) = 0) ∧
        (∀ m, m < 64 → pop6 m = 2 → zf m = 0) := by
      intro i hi hzi
      have hpi_lt : 1 <<< i < 64 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hz_eq (1 <<< i) hpi_lt] at hzi
      have hpiS : subsetMask (1 <<< i) S = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
          ((List.all_eq_true.mp range64_props) (1 <<< i) (List.mem_range.mpr hpi_lt))).1).1
      constructor
      · intro j hj hji
        have hpj_lt : 1 <<< j < 64 := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hz_eq (1 <<< j) hpj_lt]
        have hpjS : subsetMask (1 <<< j) S = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
            ((List.all_eq_true.mp range64_props) (1 <<< j) (List.mem_range.mpr hpj_lt))).1).1
        have hne : ((1 <<< i) ||| (1 <<< j)) ≠ (1 <<< i) := by
          intro heq
          have hjbit : memBit j ((1 <<< i) ||| (1 <<< j)) = true := by
            rw [memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]; simp
          rw [heq, memBit_one_shiftLeft] at hjbit; simp [hji] at hjbit
        have h3 : maskCard (sdiffMask S ((1 <<< i) ||| (1 <<< j))) ≥ 3 := by
          have hdisj : ((1 <<< i) &&& (1 <<< j)) = 0 := by
            apply mask_ext.mp; intro z
            rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
            by_cases hzx : z = i <;> simp [hzx, hji.symm]
          have hs := maskCard_sdiff (or_subsetMask_iff.mpr ⟨hpiS, hpjS⟩)
          rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hs
          have hS6 : maskCard S = 6 := by decide
          omega
        exact Classical.byContradiction fun hnz => by
          simp only [Int.ofNat_eq_natCast] at hzi hnz
          exact no_two_fibers_ge2_ge1 hF' hlen' hle' hS_crit hpiS hpjS hne h3 (by omega) (by omega)
      · intro m hm hpop
        rw [hz_eq m hm]
        have hmS : subsetMask m S = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
            ((List.all_eq_true.mp range64_props) m (List.mem_range.mpr hm))).1).1
        have hne : ((1 <<< i) ||| m) ≠ (1 <<< i) := by
          intro heq
          have hpop_m : maskCard m = 2 := by
            have h1 : pop6 m = 2 := hpop
            have hcard_m : (List.range 64).all (fun x => if pop6 x == 2 then maskCard x == 2 else true) = true := by decide
            have hm2 := (List.all_eq_true.mp hcard_m) m (List.mem_range.mpr hm)
            simp [h1] at hm2; exact hm2
          have hm_sub : subsetMask m (1 <<< i) = true := by rw [← heq]; exact subsetMask_or_right _ _
          have hmc := maskCard_le_of_subset hm_sub
          rw [maskCard_one_shiftLeft] at hmc; omega
        have h3 : maskCard (sdiffMask S ((1 <<< i) ||| m)) ≥ 3 := by
          have him_lt : ((1 <<< i) ||| m) < 64 := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
            have h64 : (List.range 64).all (fun x =>
              (0 < 6 && ((1 <<< 0) ||| x) < 64) && ((1 <<< 1) ||| x) < 64 &&
              ((1 <<< 2) ||| x) < 64 && ((1 <<< 3) ||| x) < 64 &&
              ((1 <<< 4) ||| x) < 64 && ((1 <<< 5) ||| x) < 64) = true := by decide
            have hx := (List.all_eq_true.mp h64) m (List.mem_range.mpr hm)
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
          have hcard := (List.all_eq_true.mp range64_props) ((1 <<< i) ||| m) (List.mem_range.mpr him_lt)
          simp only [Bool.and_eq_true, beq_iff_eq] at hcard
          have hpop_ub : pop6 ((1 <<< i) ||| m) ≤ 3 := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
            have hall : (List.range 64).all (fun x =>
              if pop6 x == 2 then
                (pop6 ((1 <<< 0) ||| x) <= 3) && (pop6 ((1 <<< 1) ||| x) <= 3) &&
                (pop6 ((1 <<< 2) ||| x) <= 3) && (pop6 ((1 <<< 3) ||| x) <= 3) &&
                (pop6 ((1 <<< 4) ||| x) <= 3) && (pop6 ((1 <<< 5) ||| x) <= 3)
              else true) = true := by decide
            have hx := (List.all_eq_true.mp hall) m (List.mem_range.mpr hm)
            simp only [hpop, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hx
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          dsimp only [S] at hcard ⊢; omega
        exact Classical.byContradiction fun hnz => by
          simp only [Int.ofNat_eq_natCast] at hzi hnz
          exact no_two_fibers_ge2_ge1 hF' hlen' hle' hS_crit hpiS hmS hne h3 (by omega) (by omega)
    have h6_w2_w1 : ∀ e, e ∈ w6Masks 2 → zf e ≥ 2 →
        ∀ w, w ∈ w6Masks 1 → (w &&& e) = 0 → zf w = 0 := by
      intro e he hze w hw hdisj
      have he_lt : e < 64 := by
        have := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp w6_masks_lt64).2) e he
        simpa using this
      have hw_lt : w < 64 := by
        have := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp w6_masks_lt64).1) w hw
        simpa using this
      rw [hz_eq e he_lt] at hze
      rw [hz_eq w hw_lt]
      have heS : subsetMask e S = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
          ((List.all_eq_true.mp range64_props) e (List.mem_range.mpr he_lt))).1).1
      have hwS : subsetMask w S = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
          ((List.all_eq_true.mp range64_props) w (List.mem_range.mpr hw_lt))).1).1
      have hw_ne0 : w ≠ 0 := by
        intro h0; subst h0; unfold w6Masks at hw
        have := (List.mem_filter.mp hw).2; simp [pop6] at this
      have hne : (e ||| w) ≠ e := by
        intro heq
        have hw_sub : subsetMask w e = true := by rw [← heq]; exact subsetMask_or_right _ _
        have hand : (w &&& e) = w := by simpa [subsetMask] using hw_sub
        rw [hdisj] at hand; exact hw_ne0 hand.symm
      have h3 : maskCard (sdiffMask S (e ||| w)) ≥ 3 := by
        have hall : (w6Masks 2).all (fun e0 => (w6Masks 1).all (fun w0 =>
            if (w0 &&& e0) == 0 then maskCard (sdiffMask 63 (e0 ||| w0)) >= 3 else true)) = true := by
          decide
        have hc := (List.all_eq_true.mp ((List.all_eq_true.mp hall) e he)) w hw
        simpa [hdisj] using hc
      exact Classical.byContradiction fun hnz => by
        simp only [Int.ofNat_eq_natCast] at hze hnz
        exact no_two_fibers_ge2_ge1 hF' hlen' hle' hS_crit heS hwS hne h3 (by omega) (by omega)
    have h6_w2_w2 : ∀ e, e ∈ w6Masks 2 → zf e ≥ 2 →
        ∀ q, q ∈ w6Masks 2 → q ≠ e → (q &&& e) ≠ 0 → zf q = 0 := by
      intro e he hze q hq hqe hov
      have he_lt : e < 64 := by
        have := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp w6_masks_lt64).2) e he
        simpa using this
      have hq_lt : q < 64 := by
        have := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp w6_masks_lt64).2) q hq
        simpa using this
      rw [hz_eq e he_lt] at hze
      rw [hz_eq q hq_lt]
      have heS : subsetMask e S = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
          ((List.all_eq_true.mp range64_props) e (List.mem_range.mpr he_lt))).1).1
      have hqS : subsetMask q S = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
          ((List.all_eq_true.mp range64_props) q (List.mem_range.mpr hq_lt))).1).1
      have hne : (e ||| q) ≠ e := by
        intro heq
        have hcards : (w6Masks 2).all (fun x => maskCard x == 2) = true := by decide
        have hce := (List.all_eq_true.mp hcards) e he
        have hcq := (List.all_eq_true.mp hcards) q hq
        simp only [beq_iff_eq] at hce hcq
        have hsub : subsetMask q e = true := by rw [← heq]; exact subsetMask_or_right _ _
        exact hqe (eq_of_subset_of_maskCard_eq hsub (by omega))
      have h3 : maskCard (sdiffMask S (e ||| q)) ≥ 3 := by
        have hall : (w6Masks 2).all (fun e0 => (w6Masks 2).all (fun q0 =>
            if (q0 != e0) && ((q0 &&& e0) != 0) then maskCard (sdiffMask 63 (e0 ||| q0)) >= 3 else true)) = true := by
          decide
        have hc := (List.all_eq_true.mp ((List.all_eq_true.mp hall) e he)) q hq
        have hcond : ((q != e) && ((q &&& e) != 0)) = true := by simp [hqe, hov]
        rw [hcond] at hc; simpa using hc
      exact Classical.byContradiction fun hnz => by
        simp only [Int.ofNat_eq_natCast] at hze hnz
        exact no_two_fibers_ge2_ge1 hF' hlen' hle' hS_crit heS hqS hne h3 (by omega) (by omega)
    exact prop_pillar2_k_ge_6_extinction rp zf (by dsimp only [rp]; simp only [Int.ofNat_eq_natCast]; omega)
      hbal (fun m hm => by dsimp only [zf]; simp [hm])
      htop hw45 hz0_r0 hz0_ub hw12_ub h6_z0 h6_w1 h6_w2_w1 h6_w2_w2
  · -- Case |K| = 5 (Theorem 4.2)
    have hK5_eq : maskCard (critMask F t) = 5 := by omega
    let K := critMask F t
    let S5 := maskElems K
    have hS5_nd : S5.Nodup := maskElems_nodup K
    have hS5_len : S5.length = 5 := hK5_eq
    have hS5_crit : ∀ x ∈ S5, memBit x K = true := fun _ hx => mem_maskElems.mp hx
    obtain ⟨hF', hlen', hle', hU'_iff, hcrit_lt, hcrit_mid, hcrit_ge⟩ :=
      relabel_crit_setup hF hlen hle hS5_nd hS5_crit
    let rest := (maskElems (unionAll F)).filter (fun x => !S5.contains x)
    let F' := relabelFamily (S5 ++ rest) F
    change MinimalCounterexample 5 F' at hF'
    change F'.length = 2 * t at hlen'
    change ∀ i, freq F' i ≤ t at hle'
    change ∀ j, memBit j (unionAll F') = true ↔ j < _ at hU'_iff
    have hK'_eq : critMask F' t = 31 := by
      apply mask_ext.mp; intro j
      by_cases hj5 : j < 5
      · have h31 : memBit j 31 = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h31]
        exact hcrit_lt j (by rw [hS5_len]; exact hj5)
      · have h31 : memBit j 31 = false := by
          by_cases hj32 : j < 32
          · have hchk : (List.range 32).all (fun x => if 5 ≤ x then !memBit x 31 else true) = true := by decide
            have hx := (List.all_eq_true.mp hchk) j (List.mem_range.mpr hj32)
            have h5 : 5 ≤ j := by omega
            simp [h5] at hx; exact hx
          · exact testBit_false_of_ge (by omega : (31 : Nat) ≤ j)
        rw [h31]
        by_cases hjc : j < (S5 ++ rest).length
        · rw [hcrit_mid j (by rw [hS5_len]; omega) hjc]
          have hmem_rest : rest.getD (j - S5.length) 0 ∈ rest := by
            apply getD_mem_of_lt 0
            rw [List.length_append, hS5_len] at hjc; rw [hS5_len]; omega
          have hnot : ¬ S5.contains (rest.getD (j - S5.length) 0) = true := by
            have := (List.mem_filter.mp hmem_rest).2; simp_all
          cases hb : memBit (rest.getD (j - S5.length) 0) (critMask F t) with
          | false => rfl
          | true =>
            exfalso; apply hnot
            exact (contains_iff_mem_nat S5 _).mpr (mem_maskElems.mpr hb)
        · exact hcrit_ge j (Nat.le_of_not_lt hjc)
    let S := (31 : Nat)
    let R' := sdiffMask (unionAll F') S
    let A_top := barFamily R' (fiberTrace F' S S)
    let r := Int.ofNat (maskCard R')
    let aNat := (icAtoms A_top).length
    let bNat := (icRank2 A_top).length
    let SNat := barSum A_top - maskCard R'
    let zf : Nat → Int := fun m => if m < 32 then Int.ofNat (fiberTrace F' S m).length else 0
    have hS_crit : subsetMask S (critMask F' t) = true := by rw [hK'_eq]; exact subsetMask_refl 31
    have hA_lt32 : ∀ A ∈ F', (A &&& S) < 32 := fun A _ =>
      Nat.lt_of_le_of_lt Nat.and_le_right (by decide : S < 32)
    have hbal : ∀ i, i < 5 → bal5 zf i = 0 := by
      intro i hi
      have hiS : memBit i S = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      have hfc : freq F' i = t := ((memBit_critMask_iff F' t i).mp (memBit_of_subsetMask hS_crit hiS)).2
      have hb := bal_eq_zero_of_crit hlen' hfc hiS hA_lt32
      unfold bal5
      have hcongr : ((List.range 32).map (fun m => if m.testBit i then zf m else -zf m)).sum =
          ((List.range 32).map (fun m =>
            let z := Int.ofNat (fiberTrace F' S m).length
            if m.testBit i then z else -z)).sum := by
        apply listSum_map_congr; intro m hm
        have hm32 := List.mem_range.mp hm
        dsimp only [zf]; simp [hm32]
      rw [hcongr]; exact hb
    have hz_eq : ∀ m, m < 32 → zf m = Int.ofNat (fiberTrace F' S m).length := fun m hm => by
      dsimp only [zf]; simp [hm]
    have hz0_r0 : r = 0 → zf 0 = 0 := by
      intro hr0
      rw [hz_eq 0 (by decide)]
      have hR0 : R' = 0 := Classical.byContradiction fun hne => by
        have := maskCard_pos_iff.mpr hne; dsimp only [r] at hr0; simp only [Int.ofNat_eq_natCast] at hr0; omega
      have h0S : subsetMask 0 S = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
      have h0 := (lem_full_top_fiber_h2 hF' hlen' hle' hS_crit h0S (by decide)).2.2 hR0
      simp only [Int.ofNat_eq_natCast]; omega
    have hz0_ub : zf 0 ≤ 1 := by
      rw [hz_eq 0 (by decide), show S = critMask F' t from hK'_eq.symm]
      have := lem_p2_n15d hF' hlen' hle' (by rw [hK'_eq]; decide)
      simp only [Int.ofNat_eq_natCast]; omega
    have htop : zf 31 ≥ r + 1 := by
      rw [hz_eq 31 (by decide)]
      have hlb := lem_full_top_top_lb hF' hlen' hle' hS_crit
      dsimp only [r, R', S] at *; simp only [Int.ofNat_eq_natCast] at *; omega
    have hw34 : ∀ m, m < 32 → pop5 m = 3 ∨ pop5 m = 4 → zf m ≥ 1 := by
      intro m hm hpop
      rw [hz_eq m hm]
      have hp := (List.all_eq_true.mp range32_props) m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      have hmS : subsetMask m S = true := hp.1.1
      have hcard : maskCard (sdiffMask S m) = 5 - pop5 m := hp.1.2
      have h1 : 1 ≤ maskCard (sdiffMask S m) := by rcases hpop with h | h <;> omega
      have h2 : maskCard (sdiffMask S m) ≤ 2 := by rcases hpop with h | h <;> omega
      have hge := lem_full_top_coatom_mem hF' hlen' hle' hS_crit hmS h1 h2
      simp only [Int.ofNat_eq_natCast]; omega
    have hr0_w12 : r = 0 → ∀ m, m < 32 → pop5 m = 1 ∨ pop5 m = 2 → zf m ≤ 1 := by
      intro hr0 m hm hpop
      rw [hz_eq m hm]
      have hp := (List.all_eq_true.mp range32_props) m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      have hmS : subsetMask m S = true := hp.1.1
      have hcard : maskCard (sdiffMask S m) = 5 - pop5 m := hp.1.2
      have h3 : maskCard (sdiffMask S m) ≥ 3 := by rcases hpop with h | h <;> omega
      have hub := (lem_full_top_fiber_h2 hF' hlen' hle' hS_crit hmS h3).2.1
      dsimp only [r, R', S] at *; simp only [Int.ofNat_eq_natCast] at *; omega
    have hn20a_2b : ∀ i, i < 5 → zf (1 <<< i) ≥ 2 →
        (∀ j, j < 5 → j ≠ i → zf (1 <<< j) = 0 ∧ zf ((1 <<< i) ||| (1 <<< j)) = 0) ∧
        (∀ e ∈ w5Masks 2, (e &&& (1 <<< i)) = 0 → zf ((1 <<< i) ||| e) - zf (1 <<< i) - zf e + r + 1 ≥ 0) := by
      intro i hi hzi
      have hpi_lt : 1 <<< i < 32 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hz_eq (1 <<< i) hpi_lt] at hzi
      have hiS : memBit i S = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      have hS5' : maskCard S = 5 := by decide
      constructor
      · intro j hj hji
        have hpj_lt : 1 <<< j < 32 := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        have hpij_lt : ((1 <<< i) ||| (1 <<< j)) < 32 := by
          have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
            rcases hj5 with rfl | rfl | rfl | rfl | rfl <;> decide
        have hjS : memBit j S = true := by
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        have hres := lem_p2_n16b hF' hlen' hle' hS_crit hS5' (Ne.symm hji) hiS hjS (by
          simp only [Int.ofNat_eq_natCast] at hzi; omega)
        rw [hz_eq (1 <<< j) hpj_lt, hz_eq ((1 <<< i) ||| (1 <<< j)) hpij_lt, hres.1, hres.2]
        exact ⟨rfl, rfl⟩
      · intro e he hdisj
        have he' := (List.all_eq_true.mp w5_masks_props.2.2.2.2.2.1) e he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'
        have hie_lt : ((1 <<< i) ||| e) < 32 := by
          have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          have hall : (List.range 32).all (fun x =>
            ((1 <<< 0) ||| x) < 32 && ((1 <<< 1) ||| x) < 32 &&
            ((1 <<< 2) ||| x) < 32 && ((1 <<< 3) ||| x) < 32 &&
            ((1 <<< 4) ||| x) < 32) = true := by decide
          have hx := (List.all_eq_true.mp hall) e (List.mem_range.mpr he'.1)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
          rcases hi5 with rfl | rfl | rfl | rfl | rfl <;> omega
        have hpiS : subsetMask (1 <<< i) S = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
            ((List.all_eq_true.mp range32_props) (1 <<< i) (List.mem_range.mpr hpi_lt))).1).1
        have heS : subsetMask e S = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
            ((List.all_eq_true.mp range32_props) e (List.mem_range.mpr he'.1))).1).1
        have hpi3 : maskCard (sdiffMask S (1 <<< i)) ≥ 3 := by
          have hs := maskCard_sdiff hpiS
          rw [maskCard_one_shiftLeft, hS5'] at hs; omega
        have he3 : maskCard (sdiffMask S e) ≥ 3 := by
          have hp := (List.all_eq_true.mp range32_props) e (List.mem_range.mpr he'.1)
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
          dsimp only [S]; omega
        have hpne : ((1 <<< i) ||| e) ≠ (1 <<< i) := by
          intro heq
          have he_sub : subsetMask e (1 <<< i) = true := by rw [← heq]; exact subsetMask_or_right _ _
          have hand : (e &&& (1 <<< i)) = e := by simpa [subsetMask] using he_sub
          rw [hdisj] at hand
          have he0 : e = 0 := hand.symm
          subst he0; simp [pop5] at he'
        have hqne : ((1 <<< i) ||| e) ≠ e := by
          intro heq
          have hp_sub : subsetMask (1 <<< i) e = true := by rw [← heq]; exact subsetMask_or_left _ _
          have hand : ((1 <<< i) &&& e) = (1 <<< i) := by simpa [subsetMask] using hp_sub
          have hcomm : (e &&& (1 <<< i)) = (1 <<< i) := by rw [Nat.and_comm]; exact hand
          rw [hdisj] at hcomm
          have h10 : (1 <<< i) = 0 := hcomm.symm
          have hb := congrArg (memBit i) h10
          rw [memBit_one_shiftLeft, memBit_zero] at hb; simp at hb
        have hn20 := lem_p2_n20a hF' hlen' hle' hS_crit hpiS heS hpi3 he3 hpne hqne
        rw [hz_eq ((1 <<< i) ||| e) hie_lt, hz_eq (1 <<< i) hpi_lt, hz_eq e he'.1]
        dsimp only [r, R', S] at *; simp only [Int.ofNat_eq_natCast] at *; omega
    have hn20a_overlap : ∀ pq ∈ overlapPairs30, zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1 ≥ 0 := by
      intro pq hpq
      have hpr := (List.all_eq_true.mp overlapPairs30_props) pq hpq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hpr
      have hp1_lt := hpr.1.1.1.1.1.1
      have hp2_lt := hpr.1.1.1.1.1.2
      have hpor_lt := hpr.1.1.1.1.2
      have hpop1 := hpr.1.1.1.2
      have hpop2 := hpr.1.1.2
      have hne1 := hpr.1.2
      have hne2 := hpr.2
      have hp1_prop := (List.all_eq_true.mp range32_props) pq.1 (List.mem_range.mpr hp1_lt)
      have hp2_prop := (List.all_eq_true.mp range32_props) pq.2 (List.mem_range.mpr hp2_lt)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp1_prop hp2_prop
      have hp1S := hp1_prop.1.1
      have hp2S := hp2_prop.1.1
      have hp1_3 : maskCard (sdiffMask S pq.1) ≥ 3 := by dsimp only [S]; omega
      have hp2_3 : maskCard (sdiffMask S pq.2) ≥ 3 := by dsimp only [S]; omega
      have hn20 := lem_p2_n20a hF' hlen' hle' hS_crit hp1S hp2S hp1_3 hp2_3 hne1 hne2
      rw [hz_eq (pq.1 ||| pq.2) hpor_lt, hz_eq pq.1 hp1_lt, hz_eq pq.2 hp2_lt]
      dsimp only [r, R', S] at *; simp only [Int.ofNat_eq_natCast] at *; omega
    have h_even_surplus :
        r ≥ 1 → zf 0 = 1 → zf 31 = r + 1 →
        (∀ m ∈ w5Masks 1, zf m = 1) →
        (∀ m ∈ w5Masks 2, 2 * zf m = r + 2) →
        (∀ m ∈ w5Masks 3, zf m = 1) →
        (∀ m ∈ w5Masks 4, zf m = 1) →
        2 * Int.ofNat SNat ≥ r * r - 2 * r + 14 ∧
        1 ≤ Int.ofNat aNat ∧ Int.ofNat aNat ≤ r ∧
        0 ≤ Int.ofNat bNat ∧ Int.ofNat bNat ≤ r - Int.ofNat aNat ∧
        Int.ofNat SNat * (Int.ofNat SNat - Int.ofNat bNat) ≤
          Int.ofNat aNat * (Int.ofNat aNat - 1) * Int.ofNat bNat := by
      intro hr1 hz0_1 hz31 hw1 hw2 hw3 hw4
      have hr1_nat : maskCard R' ≥ 1 := by
        dsimp only [r] at hr1; simp only [Int.ofNat_eq_natCast] at hr1; omega
      have hnd_A : A_top.Nodup := barFamily_nodup (fiberTrace_nodup hF'.1.1.1 S S)
        (fun B hB => fiberTrace_subset_R rfl (fun X hX => subset_unionAll hX) hB)
      have hic_A : IntersectionClosed A_top :=
        barFamily_intersectionClosed (fiberTrace_unionClosed hF'.1.1.2.2.2 S S)
      have hsub_A : ∀ D ∈ A_top, subsetMask D R' = true := fun D hD => barFamily_subset hD
      have hH3_A : HeightAtMost A_top 3 :=
        lem_top_fiber_h3 hF' hlen' hle' hK'_eq.symm (by decide : maskCard S ≥ 3)
      obtain ⟨h0_A, hc_mem, hc_hit, hc_min, hc_inj⟩ :=
        lem_maxAvoid_cbar_top hF' hlen' hle' hS_crit
      have hp35 := prop_p3_n35b (fun u => sdiffMask R' (sdiffMask (maxAvoid F' u) S))
        hr1_nat hnd_A h0_A hic_A hsub_A hH3_A hc_mem hc_hit hc_min hc_inj
      dsimp only at hp35
      rcases hp35 with ⟨ha1_nat, har_nat, hAlen, hbra, _, hbar_eq, _, _, hquad, _⟩
      have hAlen_eq : A_top.length = maskCard R' + 1 := by
        have hbl := barFamily_length R' (fiberTrace F' S S)
        rw [hz_eq 31 (by decide)] at hz31
        dsimp only [r, S] at hz31 hbl
        change A_top.length = (fiberTrace F' 31 31).length at hbl
        simp only [Int.ofNat_eq_natCast] at hz31; omega
      have hab_r : aNat + bNat = maskCard R' := by omega
      have hquad_mul : 4 * (Int.ofNat aNat * (Int.ofNat aNat - 1) * Int.ofNat bNat -
          Int.ofNat SNat * (Int.ofNat SNat - Int.ofNat bNat)) ≥ 0 := by
        have hlhs :
            4 * (Int.ofNat aNat * (Int.ofNat aNat - 1) * Int.ofNat bNat -
              Int.ofNat SNat * (Int.ofNat SNat - Int.ofNat bNat)) =
            Int.ofNat (bNat * bNat + 4 * aNat * (aNat - 1) * bNat) -
              (2 * Int.ofNat SNat - Int.ofNat bNat) * (2 * Int.ofNat SNat - Int.ofNat bNat) := by
          have ha_ge1 : Int.ofNat (aNat - 1) = Int.ofNat aNat - 1 := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [int_ofNat_add, int_ofNat_mul, int_ofNat_mul, int_ofNat_mul, int_ofNat_mul, ha_ge1]
          grind
        rw [hlhs]; exact Int.sub_nonneg_of_le hquad
      have hquad_res : Int.ofNat SNat * (Int.ofNat SNat - Int.ofNat bNat) ≤
          Int.ofNat aNat * (Int.ofNat aNat - 1) * Int.ofNat bNat := by omega
      -- Compute 2 * t from the 32 fibers
      have hlen_fib : Int.ofNat F'.length =
          ((List.range 32).map (fun m => Int.ofNat (fiberTrace F' S m).length)).sum := by
        have hf_pos := sum_range_filter_mask_int F' S 32 hA_lt32 (fun _ => true)
        have hflt : F'.filter (fun _ => true) = F' := List.filter_eq_self.mpr (fun _ _ => rfl)
        rw [hflt] at hf_pos
        rw [← hf_pos]
        apply listSum_map_congr; intro m _
        simp [fiberTrace]
      have hlen_w : Int.ofNat F'.length = 6 * r + 32 := by
        rw [hlen_fib]
        have heq_zf : ((List.range 32).map (fun m => Int.ofNat (fiberTrace F' S m).length)).sum =
            ((List.range 32).map zf).sum := by
          apply listSum_map_congr; intro m hm
          exact (hz_eq m (List.mem_range.mp hm)).symm
        rw [heq_zf, sum_range32_eq_weights zf, hz0_1, hz31]
        have hw1_sum : ((w5Masks 1).map zf).sum = 5 := by
          have h5 : ((w5Masks 1).map (fun _ => (1 : Int))).sum = 5 := by decide
          rw [← h5]; exact listSum_map_congr hw1
        have hw2_sum : 2 * ((w5Masks 2).map zf).sum = 10 * (r + 2) := by
          have h2m : 2 * ((w5Masks 2).map zf).sum = ((w5Masks 2).map (fun m => 2 * zf m)).sum := by
            rw [listSum_map_smul]
          have h10 : ((w5Masks 2).map (fun _ => r + 2)).sum = 10 * (r + 2) := by
            have hcon := listSum_map_smul (r + 2) (w5Masks 2) (fun _ => (1 : Int))
            have h1 : ((w5Masks 2).map (fun _ => (1 : Int))).sum = 10 := by decide
            have h2 : ((w5Masks 2).map (fun m => (r + 2) * 1)).sum = ((w5Masks 2).map (fun _ => r + 2)).sum := by
              apply listSum_map_congr; intro _ _; omega
            rw [← h2, ← hcon, h1]; omega
          rw [h2m, ← h10]
          exact listSum_map_congr hw2
        have hw3_sum : ((w5Masks 3).map zf).sum = 10 := by
          have h10 : ((w5Masks 3).map (fun _ => (1 : Int))).sum = 10 := by decide
          rw [← h10]; exact listSum_map_congr hw3
        have hw4_sum : ((w5Masks 4).map zf).sum = 5 := by
          have h5 : ((w5Masks 4).map (fun _ => (1 : Int))).sum = 5 := by decide
          rw [← h5]; exact listSum_map_congr hw4
        omega
      have ht_val : (Int.ofNat t : Int) = 3 * r + 16 := by
        have h2t : (Int.ofNat F'.length : Int) = 2 * Int.ofNat t := by
          rw [hlen']; simp only [Int.ofNat_eq_natCast]; omega
        omega
      -- Global avoidance lower bound
      have hglob := global_avoid_sum_lb 5 t hlen' hle' (and_sdiffMask_right (unionAll F') S) hA_lt32
      have hglob_int : 2 * (r * (3 * r + 16)) ≤
          2 * ((List.range 32).map (fun m => Int.ofNat (avoidSum R' (fiberTrace F' S m)))).sum := by
        have hsum_cast :
            ((List.range 32).map (fun m => Int.ofNat (avoidSum R' (fiberTrace F' S m)))).sum =
            Int.ofNat ((List.range 32).map (fun p => avoidSum R' (fiberTrace F' S p))).sum := by
          clear hglob ht_val hlen_w hlen_fib hquad_res hquad_mul hAlen_eq hbar_eq
          induction (List.range 32) with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            simp only [Int.ofNat_eq_natCast]; omega
        have hglob_i : Int.ofNat (maskCard R' * t) ≤
            Int.ofNat ((List.range 32).map (fun p => avoidSum R' (fiberTrace F' S p))).sum :=
          Int.ofNat_le.mpr hglob
        rw [hsum_cast]
        have hmul : Int.ofNat (maskCard R' * t) = r * (3 * r + 16) := by
          dsimp only [r]; rw [int_ofNat_mul, ht_val]
        rw [hmul] at hglob_i
        omega
      -- Per-weight avoidance upper bounds
      let avf : Nat → Int := fun m => Int.ofNat (avoidSum R' (fiberTrace F' S m))
      change 2 * (r * (3 * r + 16)) ≤ 2 * ((List.range 32).map avf).sum at hglob_int
      have hav_sum : ((List.range 32).map avf).sum =
          avf 0 + ((w5Masks 1).map avf).sum + ((w5Masks 2).map avf).sum +
          ((w5Masks 3).map avf).sum + ((w5Masks 4).map avf).sum + avf 31 :=
        sum_range32_eq_weights avf
      -- Weight 0: avf 0 ≤ r - 2
      have hav0 : avf 0 ≤ r - 2 := by
        have hlen0 : (fiberTrace F' S 0).length = 1 := by
          rw [hz_eq 0 (by decide)] at hz0_1; simp only [Int.ofNat_eq_natCast] at hz0_1; omega
        obtain ⟨A, hA_eq⟩ : ∃ A, fiberTrace F' S 0 = [A] := by
          cases hL : fiberTrace F' S 0 with
          | nil => rw [hL] at hlen0; simp at hlen0
          | cons a tL =>
            cases tL with
            | nil => exact ⟨a, rfl⟩
            | cons _ _ => rw [hL] at hlen0; simp at hlen0
        have hAmem : A ∈ fiberTrace F' S 0 := by rw [hA_eq]; simp
        have h0S : subsetMask 0 S = true := subsetMask_iff.mpr fun _ h => by rw [memBit_zero] at h; cases h
        have hA' := (fiberTrace_mem_iff h0S).mp hAmem
        have hAF : A ∈ F' := by simpa using hA'.2
        have hA_card : maskCard A ≥ 2 := no_singletons hF'.1 A hAF
        have hAR : subsetMask A R' = true := hA'.1
        have hcard_le := maskCard_le_of_subset hAR
        have hcard_sd := maskCard_sdiff hAR
        dsimp only [avf, avoidSum]; rw [hA_eq]; simp only [List.map_singleton, List.sum_singleton]
        dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
      -- Weight 1: avf m ≤ r - 1 for m ∈ w5Masks 1
      have hav1 : ((w5Masks 1).map avf).sum ≤ 5 * (r - 1) := by
        have h5 : ((w5Masks 1).map (fun _ => r - 1)).sum = 5 * (r - 1) := by
          have hcon := listSum_map_smul (r - 1) (w5Masks 1) (fun _ => (1 : Int))
          have h1 : ((w5Masks 1).map (fun _ => (1 : Int))).sum = 5 := by decide
          have h2 : ((w5Masks 1).map (fun m => (r - 1) * 1)).sum = ((w5Masks 1).map (fun _ => r - 1)).sum := by
            apply listSum_map_congr; intro _ _; omega
          rw [← h2, ← hcon, h1]; omega
        rw [← h5]
        apply listSum_map_le
        intro m hm
        have hm' := (List.all_eq_true.mp w5_masks_props.2.2.2.2.1) m hm
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm'
        have hm1 := hw1 m hm
        rw [hz_eq m hm'.1] at hm1
        have hlen1 : (fiberTrace F' S m).length = 1 := by
          simp only [Int.ofNat_eq_natCast] at hm1; omega
        obtain ⟨A, hA_eq⟩ : ∃ A, fiberTrace F' S m = [A] := by
          cases hL : fiberTrace F' S m with
          | nil => rw [hL] at hlen1; simp at hlen1
          | cons a tL =>
            cases tL with
            | nil => exact ⟨a, rfl⟩
            | cons _ _ => rw [hL] at hlen1; simp at hlen1
        have hAmem : A ∈ fiberTrace F' S m := by rw [hA_eq]; simp
        have hmS : subsetMask m S = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
            ((List.all_eq_true.mp range32_props) m (List.mem_range.mpr hm'.1))).1).1
        have hA' := (fiberTrace_mem_iff hmS).mp hAmem
        have hAm_card : maskCard (A ||| m) ≥ 2 := no_singletons hF'.1 (A ||| m) hA'.2
        have hdisj : (A &&& m) = 0 := by
          apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
          cases hzm : memBit z m with
          | false => simp
          | true =>
            have hzS := memBit_of_subsetMask hmS hzm
            cases hza : memBit z A with
            | false => rfl
            | true =>
              have := memBit_of_subsetMask hA'.1 hza
              rw [memBit_sdiffMask, hzS] at this; simp at this
        have hcm : maskCard m = 1 := by
          have hall : (w5Masks 1).all (fun x => maskCard x == 1) = true := by decide
          simpa using (List.all_eq_true.mp hall) m hm
        have hca_ge1 : maskCard A ≥ 1 := by
          have := maskCard_or_disjoint hdisj; omega
        have hAR : subsetMask A R' = true := hA'.1
        have hcard_le := maskCard_le_of_subset hAR
        have hcard_sd := maskCard_sdiff hAR
        dsimp only [avf, avoidSum]; rw [hA_eq]; simp only [List.map_singleton, List.sum_singleton]
        dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
      -- Weight 2: 2 * sum_{w=2} avf ≤ 5 * r * r + 20 * r
      have hav2 : 2 * ((w5Masks 2).map avf).sum ≤ 5 * (r * r) + 20 * r := by
        have hitem : ∀ m ∈ w5Masks 2, 4 * avf m ≤ r * r + 4 * r := by
          intro m hm
          have hm' := (List.all_eq_true.mp w5_masks_props.2.2.2.2.2.1) m hm
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm'
          have hm2 := hw2 m hm
          rw [hz_eq m hm'.1] at hm2
          have hp := (List.all_eq_true.mp range32_props) m (List.mem_range.mpr hm'.1)
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
          have hmS := hp.1.1
          have hcard : maskCard (sdiffMask S m) = 5 - pop5 m := hp.1.2
          have h3 : maskCard (sdiffMask S m) ≥ 3 := by dsimp only [S]; omega
          have hfib_h2 := (lem_full_top_fiber_h2 hF' hlen' hle' hS_crit hmS h3).1
          have hne_m : fiberTrace F' S m ≠ [] := by
            intro hem; rw [hem, List.length_nil] at hm2
            dsimp only [r] at hm2; simp only [Int.ofNat_eq_natCast] at hm2; omega
          have hsub_m : ∀ X ∈ fiberTrace F' S m, subsetMask X R' = true := fun X hX =>
            ((fiberTrace_mem_iff hmS).mp hX).1
          have hub := lem_h2_avoidance_sum (fiberTrace_nodup hF'.1.1.1 S m) hne_m
            (fiberTrace_unionClosed hF'.1.1.2.2.2 S m) hfib_h2 hsub_m
          let z := (fiberTrace F' S m).length
          have hz_ge1 : z ≥ 1 := by
            dsimp only [z, r] at hm2 ⊢; simp only [Int.ofNat_eq_natCast] at hm2; omega
          have hzm1 : (Int.ofNat (z - 1) : Int) = Int.ofNat z - 1 := by
            simp only [Int.ofNat_eq_natCast]; omega
          have h4ub : 4 * avf m ≤ 4 * (Int.ofNat z * r - Int.ofNat ((z - 1) * (z - 1))) := by
            dsimp only [avf, r, z] at *; simp only [Int.ofNat_eq_natCast] at *; omega
          have halg : 4 * (Int.ofNat z * r - Int.ofNat ((z - 1) * (z - 1))) = r * r + 4 * r := by
            have hz2 : 2 * Int.ofNat z = r + 2 := by dsimp only [z]; exact hm2
            have hmul : (Int.ofNat ((z - 1) * (z - 1)) : Int) = (Int.ofNat z - 1) * (Int.ofNat z - 1) := by
              rw [int_ofNat_mul, hzm1]
            rw [hmul]
            have h2z : 2 * Int.ofNat z = r + 2 := hz2
            grind
          omega
        have hsum4 : 4 * ((w5Masks 2).map avf).sum ≤ 10 * (r * r + 4 * r) := by
          have h4m : 4 * ((w5Masks 2).map avf).sum = ((w5Masks 2).map (fun m => 4 * avf m)).sum := by
            rw [listSum_map_smul]
          have h10 : ((w5Masks 2).map (fun _ => r * r + 4 * r)).sum = 10 * (r * r + 4 * r) := by
            have hcon := listSum_map_smul (r * r + 4 * r) (w5Masks 2) (fun _ => (1 : Int))
            have h1 : ((w5Masks 2).map (fun _ => (1 : Int))).sum = 10 := by decide
            have h2 : ((w5Masks 2).map (fun m => (r * r + 4 * r) * 1)).sum =
                ((w5Masks 2).map (fun _ => r * r + 4 * r)).sum := by
              apply listSum_map_congr; intro _ _; omega
            rw [← h2, ← hcon, h1]; grind
          rw [h4m, ← h10]
          exact listSum_map_le hitem
        omega
      -- Weight 3 and Weight 4: avf m = 0
      have hav3 : ((w5Masks 3).map avf).sum = 0 := by
        calc ((w5Masks 3).map avf).sum
            = ((w5Masks 3).map (fun _ => (0 : Int))).sum := by
              apply listSum_map_congr; intro m hm
              have hm' := (List.all_eq_true.mp w5_masks_props.2.2.2.2.2.2.1) m hm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm'
              have hm3 := hw3 m hm
              rw [hz_eq m hm'.1] at hm3
              have hp := (List.all_eq_true.mp range32_props) m (List.mem_range.mpr hm'.1)
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
              have hRmem := r_mem_fiberTrace_of_coatom hF' hlen' hle' hS_crit hp.1.1
                (by dsimp only [S]; omega) (by dsimp only [S]; omega)
              have hlen1 : (fiberTrace F' S m).length = 1 := by
                simp only [Int.ofNat_eq_natCast] at hm3; omega
              have heq_list : fiberTrace F' S m = [R'] := by
                cases hL : fiberTrace F' S m with
                | nil => rw [hL] at hlen1; simp at hlen1
                | cons a tL =>
                  cases tL with
                  | nil => rw [hL] at hRmem; simp at hRmem; subst hRmem; rfl
                  | cons _ _ => rw [hL] at hlen1; simp at hlen1
              dsimp only [avf, avoidSum]; rw [heq_list]
              have h0eq : sdiffMask R' R' = 0 := by
                apply mask_ext.mp; intro z; rw [memBit_sdiffMask, memBit_zero]; cases memBit z R' <;> rfl
              simp [h0eq, maskCard_zero]
          _ = 0 := listSum_map_zero _
      have hav4 : ((w5Masks 4).map avf).sum = 0 := by
        calc ((w5Masks 4).map avf).sum
            = ((w5Masks 4).map (fun _ => (0 : Int))).sum := by
              apply listSum_map_congr; intro m hm
              have hm' := (List.all_eq_true.mp w5_masks_props.2.2.2.2.2.2.2) m hm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm'
              have hm4 := hw4 m hm
              rw [hz_eq m hm'.1] at hm4
              have hp := (List.all_eq_true.mp range32_props) m (List.mem_range.mpr hm'.1)
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
              have hRmem := r_mem_fiberTrace_of_coatom hF' hlen' hle' hS_crit hp.1.1
                (by dsimp only [S]; omega) (by dsimp only [S]; omega)
              have hlen1 : (fiberTrace F' S m).length = 1 := by
                simp only [Int.ofNat_eq_natCast] at hm4; omega
              have heq_list : fiberTrace F' S m = [R'] := by
                cases hL : fiberTrace F' S m with
                | nil => rw [hL] at hlen1; simp at hlen1
                | cons a tL =>
                  cases tL with
                  | nil => rw [hL] at hRmem; simp at hRmem; subst hRmem; rfl
                  | cons _ _ => rw [hL] at hlen1; simp at hlen1
              dsimp only [avf, avoidSum]; rw [heq_list]
              have h0eq : sdiffMask R' R' = 0 := by
                apply mask_ext.mp; intro z; rw [memBit_sdiffMask, memBit_zero]; cases memBit z R' <;> rfl
              simp [h0eq, maskCard_zero]
          _ = 0 := listSum_map_zero _
      -- Weight 5: avf 31 = r + SNat
      have hav5 : avf 31 = r + Int.ofNat SNat := by
        dsimp only [avf]
        rw [avoidSum_eq_barSum R' (fiberTrace F' S 31)]
        change Int.ofNat (barSum A_top) = r + Int.ofNat SNat
        rw [hbar_eq]; dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
      have h_lhs : 2 * (r * (3 * r + 16)) = 6 * (r * r) + 32 * r := by grind
      rw [h_lhs, hav_sum, hav3, hav4, hav5] at hglob_int
      have hsurp : 2 * Int.ofNat SNat ≥ r * r - 2 * r + 14 := by
        simp only [Int.ofNat_eq_natCast] at *; omega
      refine ⟨hsurp, ?_, ?_, ?_, ?_, hquad_res⟩
      · simp only [Int.ofNat_eq_natCast]; omega
      · dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
      · simp only [Int.ofNat_eq_natCast]; omega
      · dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
    exact thm_pillar2_k_eq_5_extinction r (Int.ofNat SNat) (Int.ofNat aNat) (Int.ofNat bNat) zf
      (by dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega)
      hbal hz0_r0 hz0_ub htop hw34 hr0_w12 hn20a_2b hn20a_overlap h_even_surplus

end FranklHeight5
