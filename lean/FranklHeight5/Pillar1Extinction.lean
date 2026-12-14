import FranklHeight5.Pillar1MinG

/-!
# Pillar 1 Extinction: Global Prefix EQ Induction and `thm_all_pairs_full_top`

Proves that no min-`g` nonfull critical pair `(x, y)` can exist by sorting `maskElems T`
in non-increasing `freq` order and running prefix EQ induction (`thm_s_ind_forces_eq` +
`thm_pillar1_nonfull_extinction`), concluding `thm_all_pairs_full_top`.
-/

namespace FranklHeight5

/-! ## Small List & Sort Helpers -/

private theorem length_insertByKey {α : Type} (le : α → α → Bool) (x : α) (L : List α) :
    (insertByKey le x L).length = L.length + 1 := by
  induction L with
  | nil => simp [insertByKey]
  | cons h t ih =>
    simp only [insertByKey]
    cases le x h <;> simp [ih]

private theorem length_sortByKey {α : Type} (le : α → α → Bool) (L : List α) :
    (sortByKey le L).length = L.length := by
  induction L with
  | nil => simp [sortByKey]
  | cons _ t ih => simp [sortByKey, length_insertByKey, ih]

private theorem getD_mem_of_lt {α : Type} {L : List α} {i : Nat} (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' => exact List.mem_cons_of_mem _ (ih (by simp at hi; omega))

private theorem pairwise_getD {α : Type} {R : α → α → Prop} {L : List α}
    (hpw : L.Pairwise R) (d : α) {i j : Nat} (hi : i < j) (hj : j < L.length) :
    R (L.getD i d) (L.getD j d) := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    have hpw' := List.pairwise_cons.mp hpw
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' => exact hpw'.1 _ (getD_mem_of_lt d (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact ih hpw'.2 (by omega) (by simp at hj; omega)

private theorem nodup_getD_ne {α : Type} {L : List α} (hnd : L.Nodup) (d : α)
    {i j : Nat} (hne : i ≠ j) (hi : i < L.length) (hj : j < L.length) :
    L.getD i d ≠ L.getD j d := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro heq; simp only [List.getD_cons_zero] at heq; apply hnd'.1; rw [heq]
        exact getD_mem_of_lt d (by simp at hj; omega)
    | succ i' =>
      cases j with
      | zero =>
        intro heq; simp only [List.getD_cons_zero] at heq; apply hnd'.1; rw [← heq]
        exact getD_mem_of_lt d (by simp at hi; omega)
      | succ j' => exact ih hnd'.2 (by omega) (by simp at hi; omega) (by simp at hj; omega)

private theorem exists_getD_eq {L : List Nat} {u : Nat} (hu : u ∈ L) :
    ∃ j < L.length, L.getD j 0 = u := by
  induction L with
  | nil => cases hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with rfl | hut
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, hju⟩ := ih hut
      exact ⟨j + 1, by simp; omega, hju⟩

private theorem elem_le_list_sum {α : Type} {L : List α} {x : α} (hx : x ∈ L) (f : α → Nat) :
    f x ≤ (L.map f).sum := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have := ih hxt; omega

private theorem sum_layerH_ie_P {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    {z1 z2 : Nat} (hz1T : memBit z1 (topAvoidPair F x y) = true)
    (hz2T : memBit z2 (topAvoidPair F x y) = true) (hzne : z1 ≠ z2) :
    ∀ L : List Nat, (∀ p ∈ L, memBit p (sdiffMask (unionAll F) (topAvoidPair F x y)) = true) →
    let T := topAvoidPair F x y
    let P := sdiffMask (unionAll F) T
    Int.ofNat (L.map (fun p => apCount F T P p z1)).sum +
      Int.ofNat (L.map (fun p => apCount F T P p z2)).sum -
      Int.ofNat (L.map (fun p => x11Count F T P p z1 z2)).sum +
      Int.ofNat (L.map (fun p => h00Count F T P p z1 z2)).sum =
    Int.ofNat L.length * (Int.ofNat t - Int.ofNat (layerG F T P).length - 1) +
      Int.ofNat (L.map (fun p => t - freq F p)).sum := by
  intro L hLP
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hpP := hLP p (by simp)
    have hps := ih (fun q hq => hLP q (by simp [hq]))
    have hie := layerH_ie_id hF hlen hle hxK hyK hne hnonfull hpP hz1T hz2T hzne
    have hfp : freq F p ≤ t := hle p
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.ofNat_eq_natCast] at hie hps ⊢
    have hmul : (↑(ps.length + 1) : Int) * (↑t - ↑(layerG F (topAvoidPair F x y) (sdiffMask (unionAll F) (topAvoidPair F x y))).length - 1) =
        ↑ps.length * (↑t - ↑(layerG F (topAvoidPair F x y) (sdiffMask (unionAll F) (topAvoidPair F x y))).length - 1) +
        (↑t - ↑(layerG F (topAvoidPair F x y) (sdiffMask (unionAll F) (topAvoidPair F x y))).length - 1) := by
      rw [Int.natCast_add, Int.add_mul]; simp
    rw [hmul]; omega

/-! ## Extinction Helpers: `errTCount`, `avoidG_s_le_1`, `Hp00` Height-2 -/

private theorem errTCount_zs_le {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (_hle : ∀ w, freq F w ≤ t) {T U : Nat} (hTU : subsetMask T U = true)
    (hU : U = unionAll F) (zs : List Nat) (hzs_mem : ∀ u, u ∈ zs ↔ u ∈ maskElems T)
    (hzs_pw : zs.Pairwise (fun a b => decide (freq F b ≤ freq F a) = true))
    (_hzs_nd : zs.Nodup) {i : Nat} (hi : i < zs.length) :
    errTCount F T (zs.getD i 0) ≤ i := by
  let z := zs.getD i 0
  have hz_mem : z ∈ maskElems T := (hzs_mem z).mp (getD_mem_of_lt 0 hi)
  have hzU : memBit z U = true := subsetMask_iff.mp hTU z (mem_maskElems.mp hz_mem)
  have hsub : ((maskElems T).filter (fun u => u != z && !memBit z (maxAvoid F u))) ⊆
      (List.range i).map (fun j => zs.getD j 0) := by
    intro u hu
    have hu1 := List.mem_filter.mp hu
    have hu_bool := (Bool.and_eq_true _ _).mp hu1.2
    have huz : u ≠ z := bne_iff_ne.mp hu_bool.1
    have hu_not : memBit z (maxAvoid F u) = false := by simpa using hu_bool.2
    obtain ⟨j, hj, hju⟩ := exists_getD_eq ((hzs_mem u).mpr hu1.1)
    by_cases hji : j < i
    · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hji, hju⟩
    · exfalso
      have hij : i < j := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hji) with rfl | hlt
        · exact absurd hju.symm huz
        · exact hlt
      have hfreq : freq F u ≤ freq F z := by
        have h1 := pairwise_getD hzs_pw 0 hij hj
        rw [hju] at h1; exact of_decide_eq_true h1
      have hsubF : ∀ A ∈ F.filter (fun A => !memBit u A),
          A ∈ F.filter (fun A => !memBit z A) := by
        intro A hA
        have hA' := List.mem_filter.mp hA
        have hsubC := subset_maxAvoid hA'.1 (by simpa using hA'.2)
        have hzA : memBit z A = false := Bool.eq_false_iff.mpr fun h => by
          rw [memBit_of_subsetMask hsubC h] at hu_not; cases hu_not
        exact List.mem_filter.mpr ⟨hA'.1, by simp [hzA]⟩
      have hle_flt := nodup_length_le_of_subset (hF.1.1.1.filter _) hsubF
      have hsu := freq_add_not_freq F u
      have hsz := freq_add_not_freq F z
      have hlen_eq : (F.filter (fun A => !memBit u A)).length =
          (F.filter (fun A => !memBit z A)).length := by omega
      have heq_flt := eq_of_nodup_subset_length_eq (hF.1.1.1.filter _) (hF.1.1.1.filter _) hsubF hlen_eq
      have huU : memBit u U = true := subsetMask_iff.mp hTU u (mem_maskElems.mp hu1.1)
      obtain ⟨B, hB, hdiff⟩ := lem_separating hF (hU ▸ huU) (hU ▸ hzU) huz
      cases huB : memBit u B with
      | false =>
        have hBz := hsubF B (List.mem_filter.mpr ⟨hB, by simp [huB]⟩)
        have hzB : memBit z B = false := by simpa using (List.mem_filter.mp hBz).2
        exact hdiff (huB.trans hzB.symm)
      | true =>
        cases hzB : memBit z B with
        | true => exact hdiff (huB.trans hzB.symm)
        | false =>
          have hBin : B ∈ F.filter (fun A => !memBit u A) :=
            heq_flt B (List.mem_filter.mpr ⟨hB, by simp [hzB]⟩)
          have huB' : memBit u B = false := by simpa using (List.mem_filter.mp hBin).2
          rw [huB] at huB'; cases huB'
  have hle_len := nodup_length_le_of_subset ((maskElems_nodup T).filter _) hsub
  simp only [List.length_map, List.length_range] at hle_len
  exact hle_len

private theorem avoidG_s_le_1_ext {F : Family} {T P : Nat} (hnd : (layerG F T P).Nodup)
    (huc : UnionClosed (layerG F T P)) (hT_G : T ∈ layerG F T P)
    (hG_H3 : HeightAtMost (layerG F T P) 3)
    (hG_iff : ∀ S, S ∈ layerG F T P ↔ subsetMask S T = true ∧ S ∈ F)
    {z1 z2 : Nat} (hz1T : memBit z1 T = true) (hz2T : memBit z2 T = true)
    (hb_false : memBit z2 (unionAll (avoidG F T P z1)) = false)
    (hb_true : memBit z1 (unionAll (avoidG F T P z2)) = true) :
    (avoidG F T P z1).length ≤ 1 := by
  exact Classical.byContradiction fun hge2 => by
    have hge2' : (avoidG F T P z1).length ≥ 2 := by omega
    have hne1 : avoidG F T P z1 ≠ [] := fun hem => by rw [hem, List.length_nil] at hge2'; omega
    let M1 := unionAll (avoidG F T P z1)
    have hM1_mem : M1 ∈ avoidG F T P z1 := unionAll_mem hne1 (avoidG_unionClosed huc)
    have hM1_G : M1 ∈ layerG F T P := (List.mem_filter.mp hM1_mem).1
    have hne_flt : (avoidG F T P z1).filter (fun A => A != M1) ≠ [] := fun hem => by
      have hsub1 : ∀ A ∈ avoidG F T P z1, A ∈ ([M1] : List Nat) := fun A hA =>
        List.mem_singleton.mpr (Classical.byContradiction fun hne =>
          have : A ∈ (avoidG F T P z1).filter (fun A => A != M1) := List.mem_filter.mpr ⟨hA, bne_iff_ne.mpr hne⟩
          by rw [hem] at this; cases this)
      have := nodup_length_le_of_subset (avoidG_nodup hnd) hsub1; simp at this; omega
    obtain ⟨A1, hA1⟩ := List.exists_mem_of_ne_nil (l := (avoidG F T P z1).filter (fun A => A != M1)) hne_flt
    have hA1_mem := (List.mem_filter.mp hA1).1
    have hA1_G : A1 ∈ layerG F T P := (List.mem_filter.mp hA1_mem).1
    have hA1_M1 : strictSubsetMask A1 M1 = true :=
      strictSubsetMask_iff.mpr ⟨by simpa using (List.mem_filter.mp hA1).2, subset_unionAll hA1_mem⟩
    obtain ⟨B, hB_mem, hz1B⟩ := List.any_eq_true.mp (by rw [← memBit_unionAll]; exact hb_true)
    have hB_G : B ∈ layerG F T P := (List.mem_filter.mp hB_mem).1
    have hz1M1 : memBit z1 M1 = false := by simpa using (List.mem_filter.mp hM1_mem).2
    have hz2B : memBit z2 B = false := by simpa using (List.mem_filter.mp hB_mem).2
    have hM1_M1B : strictSubsetMask M1 (M1 ||| B) = true :=
      strictSubsetMask_iff.mpr
        ⟨(fun heq => by have h1 := congrArg (memBit z1) heq; rw [hz1M1, memBit_or, hz1B, Bool.or_true] at h1; cases h1),
        subsetMask_or_left M1 B⟩
    have hM1B_T : strictSubsetMask (M1 ||| B) T = true :=
      strictSubsetMask_iff.mpr
        ⟨(fun heq => by have h1 := congrArg (memBit z2) heq; rw [memBit_or, hb_false, hz2B, hz2T] at h1; cases h1),
        or_subsetMask_iff.mpr ⟨((hG_iff M1).mp hM1_G).1, ((hG_iff B).mp hB_G).1⟩⟩
    have h4 := hG_H3 [A1, M1, M1 ||| B, T] (fun S hS => by
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | rfl | hS
      · exact hA1_G
      · exact hM1_G
      · exact huc M1 hM1_G B hB_G
      · simp at hS; subst hS; exact hT_G)
      (StrictChain.cons hA1_M1 (StrictChain.cons hM1_M1B (StrictChain.cons hM1B_T (StrictChain.singleton T))))
    simp at h4

private theorem hp00_height2 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    {p za zb : Nat}
    (hpP : memBit p (sdiffMask (unionAll F) (topAvoidPair F x y)) = true)
    (hzaT : memBit za (topAvoidPair F x y) = true) (hzbT : memBit zb (topAvoidPair F x y) = true)
    (hb : memBit zb (unionAll (avoidG F (topAvoidPair F x y) (sdiffMask (unionAll F) (topAvoidPair F x y)) za)) = true) :
    let T := topAvoidPair F x y
    let P := sdiffMask (unionAll F) T
    HeightAtMost ((layerHMinus F T P p).filter (fun A => !memBit za A && !memBit zb A)) 2 := by
  intro T P c hc hch
  let U := unionAll F
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_or : (T ||| P) = U := hdim.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hP_coat := (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).1
  have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpP
  have hav_ne : avoidG F T P za ≠ [] := fun hem => by
    have h0 : unionAll (avoidG F T P za) = 0 := by rw [hem]; rfl
    rw [h0, memBit_zero] at hb; cases hb
  let Ma := unionAll (avoidG F T P za)
  have hMa_mem : Ma ∈ avoidG F T P za := unionAll_mem hav_ne (avoidG_unionClosed htr.2.2.2.2.1)
  have hMa_G : Ma ∈ layerG F T P := (List.mem_filter.mp hMa_mem).1
  have hMa_za : memBit za Ma = false := by simpa using (List.mem_filter.mp hMa_mem).2
  have hMa_T : subsetMask Ma T = true := ((hG_iff Ma).mp hMa_G).1
  cases hch with
  | nil => simp
  | singleton _ => simp
  | @cons A1 A2 rest h12 hrest =>
    cases hrest with
    | singleton => simp
    | @cons _ A3 rest' h23 _ =>
      exfalso
      let Qp := sdiffMask P (1 <<< p)
      let Cp := sdiffMask U (1 <<< p)
      have hU_F : U ∈ F := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
      have hCp_F : Cp ∈ F := by
        have ht9 := lem_min5_t_ge_9 hF hlen
        have hflt : freq F p < F.length := by have := hle p; omega
        dsimp only [Cp, U]; rw [← hP_coat p hpP]; exact maxAvoid_mem hF.1.1.2.2.2 hflt
      have hA_H : ∀ A ∈ (layerHMinus F T P p).filter (fun A => !memBit za A && !memBit zb A),
          A ∈ layerH F T P p ∧ memBit za A = false ∧ memBit zb A = false := fun A hA => by
        have h1 := List.mem_filter.mp hA
        have hb' := (Bool.and_eq_true _ _).mp h1.2
        exact ⟨(List.mem_filter.mp h1.1).1, by simpa using hb'.1, by simpa using hb'.2⟩
      obtain ⟨hA1H, _, _⟩ := hA_H A1 (hc A1 (by simp))
      obtain ⟨hA2H, _, _⟩ := hA_H A2 (hc A2 (by simp))
      obtain ⟨hA3H, hA3za, hA3zb⟩ := hA_H A3 (hc A3 (by simp))
      have hA1T := ((hH_iff A1).mp hA1H).1
      have hA2T := ((hH_iff A2).mp hA2H).1
      have hA3T := ((hH_iff A3).mp hA3H).1
      have h3M_H : (A3 ||| Ma) ∈ layerH F T P p := by
        rw [Nat.or_comm]; exact htr.2.2.2.2.2.2.2.2.1 p hpP Ma hMa_G A3 hA3H
      have hzP_false : ∀ z, memBit z T = true → memBit z P = false := fun z hzT => by
        have h1 := congrArg (memBit z) hTP_disj
        rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h1; exact h1
      have hstrict_Q : ∀ A B, subsetMask A T = true → subsetMask B T = true →
          strictSubsetMask A B = true → strictSubsetMask (A ||| Qp) (B ||| Qp) = true := by
        intro A B hAT hBT hAB
        rw [strictSubsetMask_iff] at hAB ⊢
        refine ⟨fun heq => hAB.1 (mask_ext.mp fun w => ?_), ?_⟩
        · have h1 := congrArg (memBit w) heq; rw [memBit_or, memBit_or] at h1
          by_cases hwT : memBit w T = true
          · have hq : memBit w Qp = false := by
              dsimp only [Qp]; rw [memBit_sdiffMask, hzP_false w hwT]; rfl
            simpa [hq] using h1
          · have ha : memBit w A = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hAT w h)
            have hb' : memBit w B = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hBT w h)
            rw [ha, hb']
        · rw [or_subsetMask_iff]
          exact ⟨subsetMask_trans hAB.2 (subsetMask_or_left B Qp), subsetMask_or_right B Qp⟩
      have hzaQ : memBit za Qp = false := by dsimp only [Qp]; rw [memBit_sdiffMask, hzP_false za hzaT]; rfl
      have hzbQ : memBit zb Qp = false := by dsimp only [Qp]; rw [memBit_sdiffMask, hzP_false zb hzbT]; rfl
      have hs3M : strictSubsetMask (A3 ||| Qp) ((A3 ||| Ma) ||| Qp) = true := by
        rw [strictSubsetMask_iff]
        refine ⟨fun heq => ?_, or_subsetMask_iff.mpr ⟨subsetMask_trans (subsetMask_or_left A3 Ma)
          (subsetMask_or_left _ Qp), subsetMask_or_right _ Qp⟩⟩
        have h1 := congrArg (memBit zb) heq
        rw [memBit_or, memBit_or, memBit_or, hA3zb, hzbQ, hb] at h1; simp at h1
      have hsMC : strictSubsetMask ((A3 ||| Ma) ||| Qp) Cp = true := by
        rw [strictSubsetMask_iff]
        refine ⟨fun heq => ?_, subsetMask_iff.mpr fun w hw => ?_⟩
        · have hzap : za ≠ p := fun he => by subst he; rw [hzP_false za hzaT] at hpP; cases hpP
          have hzaC : memBit za Cp = true := by
            dsimp only [Cp]; rw [memBit_sdiffMask, memBit_one_shiftLeft, subsetMask_iff.mp hTU za hzaT]
            simp [beq_false_of_ne hzap]
          have h1 := congrArg (memBit za) heq
          rw [memBit_or, memBit_or, hA3za, hMa_za, hzaQ, hzaC] at h1; cases h1
        · have hwU : memBit w U = true := by
            have h3MU : subsetMask ((A3 ||| Ma) ||| Qp) U = true := by
              rw [or_subsetMask_iff, or_subsetMask_iff]
              refine ⟨⟨subsetMask_trans hA3T hTU, subsetMask_trans hMa_T hTU⟩, subsetMask_iff.mpr fun v hv => ?_⟩
              dsimp only [Qp] at hv; rw [memBit_sdiffMask] at hv
              rw [← hTP_or, memBit_or]; simp [((Bool.and_eq_true _ _).mp hv).1]
            exact subsetMask_iff.mp h3MU w hw
          have hwp : memBit w (1 <<< p) = false := by
            rw [memBit_one_shiftLeft]
            by_cases hw_eq : w = p
            · subst hw_eq
              have hwA : memBit w A3 = false := Bool.eq_false_iff.mpr fun h => by
                have := hzP_false w (subsetMask_iff.mp hA3T w h); rw [hpP] at this; cases this
              have hwM : memBit w Ma = false := Bool.eq_false_iff.mpr fun h => by
                have := hzP_false w (subsetMask_iff.mp hMa_T w h); rw [hpP] at this; cases this
              have hwQ : memBit w Qp = false := by dsimp only [Qp]; rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp
              rw [memBit_or, memBit_or, hwA, hwM, hwQ] at hw; cases hw
            · simp [beq_false_of_ne hw_eq]
          dsimp only [Cp]; rw [memBit_sdiffMask, hwU, hwp]; rfl
      have hsCU : strictSubsetMask Cp U = true := by
        rw [strictSubsetMask_iff]
        refine ⟨fun heq => ?_, subsetMask_iff.mpr fun w hw => by
          dsimp only [Cp] at hw; rw [memBit_sdiffMask] at hw; exact ((Bool.and_eq_true _ _).mp hw).1⟩
        have hpU : memBit p U = true := by rw [← hTP_or, memBit_or, hpP, Bool.or_true]
        have h1 := congrArg (memBit p) heq; dsimp only [Cp] at h1; rw [memBit_sdiffMask, memBit_one_shiftLeft, hpU] at h1; simp at h1
      have h6 : StrictChain [A1 ||| Qp, A2 ||| Qp, A3 ||| Qp, (A3 ||| Ma) ||| Qp, Cp, U] :=
        StrictChain.cons (hstrict_Q A1 A2 hA1T hA2T h12)
          (StrictChain.cons (hstrict_Q A2 A3 hA2T hA3T h23)
            (StrictChain.cons hs3M (StrictChain.cons hsMC (StrictChain.cons hsCU (StrictChain.singleton U)))))
      have hmem6 : ∀ W ∈ ([A1 ||| Qp, A2 ||| Qp, A3 ||| Qp, (A3 ||| Ma) ||| Qp, Cp, U] : List Nat), W ∈ F := by
        intro W hW; simp only [List.mem_cons] at hW
        rcases hW with rfl | rfl | rfl | rfl | rfl | h_end
        · exact ((hH_iff A1).mp hA1H).2
        · exact ((hH_iff A2).mp hA2H).2
        · exact ((hH_iff A3).mp hA3H).2
        · exact ((hH_iff (A3 ||| Ma)).mp h3M_H).2
        · exact hCp_F
        · simp at h_end; subst h_end; exact hU_F
      have hle5 := hF.1.2.1 _ hmem6 h6
      simp at hle5

private theorem hp00_elem_ap_ge {F : Family} {T P p z1 z2 u : Nat}
    (hH_nd : (layerH F T P p).Nodup) (hH_uc : UnionClosed (layerH F T P p))
    (hz1T : memBit z1 T = true)
    (hh2 : HeightAtMost ((layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A)) 2)
    (hem : (layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A) ≠ [])
    (huB : memBit u (unionAll ((layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A))) = true) :
    h00Count F T P p z1 z2 - 1 ≤ apCount F T P p u := by
  let Hp00 := (layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A)
  have hHp00_uc : UnionClosed Hp00 := fun A hA B hB => by
    have hA1 := List.mem_filter.mp hA; have hB1 := List.mem_filter.mp hB
    have hA2 := List.mem_filter.mp hA1.1; have hB2 := List.mem_filter.mp hB1.1
    have hAz := (Bool.and_eq_true _ _).mp hA1.2; have hBz := (Bool.and_eq_true _ _).mp hB1.2
    have hAB1 : memBit z1 (A ||| B) = false := by
      rw [memBit_or, show memBit z1 A = false by simpa using hAz.1, show memBit z1 B = false by simpa using hBz.1]; rfl
    have hAB2 : memBit z2 (A ||| B) = false := by
      rw [memBit_or, show memBit z2 A = false by simpa using hAz.2, show memBit z2 B = false by simpa using hBz.2]; rfl
    have hneT : (A ||| B) ≠ T := fun heq => by rw [heq, hz1T] at hAB1; cases hAB1
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hH_uc A hA2.1 B hB2.1, bne_iff_ne.mpr hneT⟩, by simp [hAB1, hAB2]⟩
  let Bmax := unionAll Hp00
  have hBmax_mem : Bmax ∈ Hp00 := unionAll_mem hem hHp00_uc
  have hsp := length_filter_add_not Hp00 (fun A => memBit u A)
  have hno_u_le1 : (Hp00.filter (fun A => !memBit u A)).length ≤ 1 := by
    by_cases h0 : Hp00.filter (fun A => !memBit u A) = []
    · rw [h0]; simp
    · have huc_nu : UnionClosed (Hp00.filter (fun A => !memBit u A)) := fun A hA B hB => by
        have hA' := List.mem_filter.mp hA; have hB' := List.mem_filter.mp hB
        refine List.mem_filter.mpr ⟨hHp00_uc A hA'.1 B hB'.1, ?_⟩
        rw [memBit_or, show memBit u A = false by simpa using hA'.2, show memBit u B = false by simpa using hB'.2]; rfl
      let Mu := unionAll (Hp00.filter (fun A => !memBit u A))
      have hMu_mem := unionAll_mem h0 huc_nu
      have hMu_Hp : Mu ∈ Hp00 := (List.mem_filter.mp hMu_mem).1
      have huMu : memBit u Mu = false := by simpa using (List.mem_filter.mp hMu_mem).2
      have hMu_B : strictSubsetMask Mu Bmax = true := strictSubsetMask_iff.mpr
        ⟨(fun heq => by rw [heq, huB] at huMu; cases huMu), subset_unionAll hMu_Hp⟩
      have hsub1 : ∀ A ∈ Hp00.filter (fun A => !memBit u A), A ∈ ([Mu] : List Nat) := fun A hA =>
        List.mem_singleton.mpr (Classical.byContradiction fun hne => by
          have hAM : strictSubsetMask A Mu = true := strictSubsetMask_iff.mpr ⟨hne, subset_unionAll hA⟩
          have h3 := hh2 [A, Mu, Bmax] (fun S hS => by
            simp only [List.mem_cons] at hS
            rcases hS with rfl | rfl | h_end
            · exact (List.mem_filter.mp hA).1
            · exact hMu_Hp
            · simp at h_end; subst h_end; exact hBmax_mem)
            (StrictChain.cons hAM (StrictChain.cons hMu_B (StrictChain.singleton Bmax)))
          simp at h3)
      have hle_mu := nodup_length_le_of_subset (((hH_nd.filter _).filter _).filter _) hsub1
      simp only [List.length_singleton] at hle_mu; exact hle_mu
  have hap_le : (Hp00.filter (fun A => memBit u A)).length ≤ apCount F T P p u :=
    nodup_length_le_of_subset (((hH_nd.filter _).filter _).filter _) fun A hA =>
      have hA1 := List.mem_filter.mp hA
      have hA2 := List.mem_filter.mp hA1.1
      List.mem_filter.mpr ⟨hA2.1, hA1.2⟩
  change Hp00.length - 1 ≤ apCount F T P p u; omega

/-! ## Main Extinction Theorem -/

private theorem min_nonfull_pair_false {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    (hmin : ∀ a b, memBit a (critMask F t) = true → memBit b (critMask F t) = true → a ≠ b →
      topAvoidPair F a b ≠ sdiffMask (unionAll F) ((1 <<< a) ||| (1 <<< b)) →
      (avoidPair F x y).length ≤ (avoidPair F a b).length) : False := by
  let U := unionAll F
  let T := topAvoidPair F x y
  let P := sdiffMask U T
  let K := critMask F t
  obtain ⟨hTK0, hk4⟩ := lem_p1_m_eq_0 hF hlen hle hxK hyK hne hnonfull hmin
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hr4 : maskCard T ≥ 4 := hdim.2.1
  have hn_eq : maskCard U = maskCard T + maskCard P := hdim.2.2.1
  have hg_ge_n : (layerG F T P).length ≥ maskCard U := hdim.2.2.2.2.1
  have htg1 : t - (layerG F T P).length ≥ 1 := hdim.2.2.2.2.2.1
  have hG_nd : (layerG F T P).Nodup := hdim.2.2.2.2.2.2.1
  have hH_nd := hdim.2.2.2.2.2.2.2.1
  have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hG_uc : UnionClosed (layerG F T P) := htr.2.2.2.2.1
  have hH_uc := htr.2.2.2.2.2.1
  have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_G : T ∈ layerG F T P := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG_H3 : HeightAtMost (layerG F T P) 3 := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let leFreq : Nat → Nat → Bool := fun a b => decide (freq F b ≤ freq F a)
  let zs := sortByKey leFreq (maskElems T)
  have hzs_len : zs.length = maskCard T := length_sortByKey leFreq (maskElems T)
  have hzs_mem : ∀ u, u ∈ zs ↔ u ∈ maskElems T := fun u => mem_sortByKey leFreq (maskElems T) u
  have hzs_nd : zs.Nodup := nodup_sortByKey leFreq (maskElems_nodup T)
  have hzs_pw : zs.Pairwise (fun a b => leFreq a b = true) :=
    pairwise_sortByKey leFreq
      (fun a b => by dsimp only [leFreq]; by_cases h : freq F b ≤ freq F a <;> simp [h]; omega)
      (fun a b c h1 h2 => by dsimp only [leFreq] at *; simp only [decide_eq_true_eq] at *; omega) _
  let m := maskCard T - 1
  let eqStep : Nat → Bool := fun i =>
    (List.range (i + 1)).all (fun j => avoidG F T P (zs.getD j 0) == avoidG F T P (zs.getD 0 0))
  have hstep0 : eqStep 0 = true := by simp [eqStep]
  have hz_notK : ∀ z, memBit z T = true → freq F z < t := fun z hzT => by
    have hzU : memBit z U = true := subsetMask_iff.mp hTU z hzT
    have hzKf : memBit z K = false := by
      have h1 := congrArg (memBit z) hTK0
      rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h1; exact h1
    have hne_t : freq F z ≠ t := fun hft => by
      have hK := (memBit_critMask_iff F t z).mpr ⟨hzU, hft⟩
      change memBit z K = true at hK; rw [hzKf] at hK; cases hK
    have := hle z; omega
  have hind : ∀ i : Nat, i < m → eqStep i = true → eqStep (i + 1) = true := by
    intro i hi_lt hi_true
    let L := i + 1
    have hTL : maskCard T ≥ L + 1 := by dsimp only [L, m] at *; omega
    have hL_lt : L < zs.length := by omega
    let z1 := zs.getD 0 0
    let z2 := zs.getD L 0
    have hz1T : memBit z1 T = true := mem_maskElems.mp ((hzs_mem z1).mp (getD_mem_of_lt 0 (by omega)))
    have hz2T : memBit z2 T = true := mem_maskElems.mp ((hzs_mem z2).mp (getD_mem_of_lt 0 hL_lt))
    have hzne : z1 ≠ z2 := nodup_getD_ne hzs_nd 0 (by dsimp only [L]; omega) (by omega) hL_lt
    have hprefix : ∀ j, j < L → avoidG F T P (zs.getD j 0) = avoidG F T P z1 := fun j hj => by
      have h1 := List.all_eq_true.mp hi_true j (List.mem_range.mpr (by omega))
      exact beq_iff_eq.mp h1
    let M1_mask := unionAll (avoidG F T P z1)
    let M2_mask := unionAll (avoidG F T P z2)
    let b21 := memBit z2 M1_mask
    let b12 := memBit z1 M2_mask
    have herr1 : errTCount F T z1 = 0 := by
      have h0 := errTCount_zs_le hF hle hTU rfl zs hzs_mem hzs_pw hzs_nd (i := 0) (by omega)
      dsimp only [z1]; omega
    have herr2_le : errTCount F T z2 ≤ L :=
      errTCount_zs_le hF hle hTU rfl zs hzs_mem hzs_pw hzs_nd (i := L) hL_lt
    have hfid1 := layer_freq_id hF hlen hle hxK hyK hne hnonfull hz1T
    have hfid2 := layer_freq_id hF hlen hle hxK hyK hne hnonfull hz2T
    have hM_card_le : ∀ {z : Nat}, memBit z T = true →
        maskCard (unionAll (avoidG F T P z)) + 1 ≤ maskCard T := fun {z} hzT => by
      have hsub : subsetMask (unionAll (avoidG F T P z)) (sdiffMask T (1 <<< z)) = true :=
        unionAll_subset_iff.mpr fun A hA => by
          have hA' := List.mem_filter.mp hA
          have hAT := ((hG_iff A).mp hA'.1).1
          have hzA : memBit z A = false := by simpa using hA'.2
          rw [subsetMask_iff]; intro w hw
          rw [memBit_sdiffMask, memBit_one_shiftLeft, subsetMask_iff.mp hAT w hw]
          have hwne : w ≠ z := fun he => by subst he; rw [hzA] at hw; cases hw
          simp [beq_false_of_ne hwne]
      have hsubz : subsetMask (1 <<< z) T = true := subsetMask_iff.mpr fun w hw => by
        rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hzT
      have hs := maskCard_sdiff hsubz; rw [maskCard_one_shiftLeft] at hs
      have hle_M := maskCard_le_of_subset hsub; omega
    have hm1_ub_nat : maskCard M1_mask + L ≤ maskCard T := by
      let Z_list := (List.range L).map (fun j => zs.getD j 0)
      have hZ_nd : Z_list.Nodup := by
        have hnd_r := List.nodup_range (n := L)
        clear hfid1 hfid2
        have hinj : ∀ j1 ∈ List.range L, ∀ j2 ∈ List.range L,
            zs.getD j1 0 = zs.getD j2 0 → j1 = j2 := fun j1 hj1 j2 hj2 heq =>
          Classical.byContradiction fun hne_j =>
            nodup_getD_ne hzs_nd 0 hne_j (by rw [List.mem_range] at hj1; omega)
              (by rw [List.mem_range] at hj2; omega) heq
        exact nodup_map_of_injOn hnd_r hinj
      have hdisj_MZ : ∀ u ∈ Z_list, u ∉ maskElems M1_mask := fun u hu hmem => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        have hjL : j < L := List.mem_range.mp hj
        obtain ⟨A, hA, huA⟩ := List.any_eq_true.mp (by rw [← memBit_unionAll]; exact mem_maskElems.mp hmem)
        rw [← hprefix j hjL] at hA
        have hAu : memBit (zs.getD j 0) A = false := by simpa using (List.mem_filter.mp hA).2
        rw [huA] at hAu; cases hAu
      have hsub_MT : ∀ u ∈ maskElems M1_mask, u ∈ maskElems T := fun u hu => by
        have hMT : subsetMask M1_mask T = true := unionAll_subset_iff.mpr fun A hA =>
          ((hG_iff A).mp (List.mem_filter.mp hA).1).1
        exact mem_maskElems.mpr (subsetMask_iff.mp hMT u (mem_maskElems.mp hu))
      have hsub_ZT : ∀ u ∈ Z_list, u ∈ maskElems T := fun u hu => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        exact (hzs_mem _).mp (getD_mem_of_lt 0 (by rw [List.mem_range] at hj; omega))
      have hcat_nd : (maskElems M1_mask ++ Z_list).Nodup :=
        List.nodup_append.mpr ⟨maskElems_nodup M1_mask, hZ_nd, fun u hu1 v hv2 heq => by subst heq; exact hdisj_MZ u hv2 hu1⟩
      have hcat_len := nodup_length_le_of_subset hcat_nd fun u hu => by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hsub_MT u h1
        · exact hsub_ZT u h2
      rw [List.length_append, List.length_map, List.length_range] at hcat_len
      exact hcat_len
    have hsum_ie := sum_layerH_ie_P hF hlen hle hxK hyK hne hnonfull hz1T hz2T hzne
      (maskElems P) (fun _ hp => mem_maskElems.mp hp)
    have hb21_pf : b21 = true →
        Int.ofNat (maskElems P).length * (Int.ofNat (maskCard M1_mask) - Int.ofNat (avoidG F T P z1).length + 1) +
          Int.ofNat ((maskElems P).map (fun p => apCount F T P p z2)).sum -
          Int.ofNat ((maskElems P).map (fun p => x11Count F T P p z1 z2)).sum -
          Int.ofNat ((maskElems P).map (fun p => h00Count F T P p z1 z2)).sum ≥ 0 := fun hb => by
      have hpt : ∀ p ∈ maskElems P, h00Count F T P p z1 z2 + x11Count F T P p z1 z2 +
          (avoidG F T P z1).length ≤ apCount F T P p z2 + maskCard M1_mask + 1 := fun p hp => by
        have hcol := lem_p1_n34a_collision_ub hF hlen hle hxK hyK hne hnonfull (mem_maskElems.mp hp) hz1T hz2T hzne hb
        dsimp only at hcol
        dsimp only [U, T, P, M1_mask] at hcol ⊢
        simp only [Int.ofNat_eq_natCast] at hcol; omega
      have hle_sum := list_sum_nat_le (maskElems P)
        (fun p => h00Count F T P p z1 z2 + x11Count F T P p z1 z2 + (avoidG F T P z1).length)
        (fun p => apCount F T P p z2 + maskCard M1_mask + 1) hpt
      simp only [list_sum_nat_add, list_sum_nat_const] at hle_sum
      have h1 := Int.ofNat_le.mpr hle_sum
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h1 ⊢
      have hmul : (↑(maskElems P).length : Int) * (↑(maskCard M1_mask) - ↑(avoidG F T P z1).length + 1) =
          ↑(maskElems P).length * ↑(maskCard M1_mask) - ↑(maskElems P).length * ↑(avoidG F T P z1).length +
          ↑(maskElems P).length := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_one]
      rw [hmul]; omega
    have hb12_pf : b12 = true →
        Int.ofNat (maskElems P).length * (Int.ofNat (maskCard T) - Int.ofNat (avoidG F T P z2).length) +
          Int.ofNat ((maskElems P).map (fun p => apCount F T P p z1)).sum -
          Int.ofNat ((maskElems P).map (fun p => x11Count F T P p z1 z2)).sum -
          Int.ofNat ((maskElems P).map (fun p => h00Count F T P p z1 z2)).sum ≥ 0 := fun hb => by
      have hM2_le := hM_card_le hz2T
      have hpt : ∀ p ∈ maskElems P, h00Count F T P p z1 z2 + x11Count F T P p z1 z2 +
          (avoidG F T P z2).length ≤ apCount F T P p z1 + maskCard T := fun p hp => by
        have hcol := lem_p1_n34a_collision_ub hF hlen hle hxK hyK hne hnonfull (mem_maskElems.mp hp) hz2T hz1T (Ne.symm hzne) hb
        have hx_sym : x11Count F T P p z2 z1 = x11Count F T P p z1 z2 := by
          dsimp only [x11Count]; apply congrArg List.length; apply List.filter_congr; intro A _; exact Bool.and_comm _ _
        have hh_sym : h00Count F T P p z2 z1 = h00Count F T P p z1 z2 := by
          dsimp only [h00Count]; apply congrArg List.length; apply List.filter_congr; intro A _; exact Bool.and_comm _ _
        dsimp only at hcol
        rw [hx_sym, hh_sym] at hcol
        dsimp only [U, T, P] at hcol hM2_le ⊢
        have hM2_int : Int.ofNat (maskCard (unionAll (avoidG F (topAvoidPair F x y) (sdiffMask (unionAll F) (topAvoidPair F x y)) z2))) + 1 ≤
            Int.ofNat (maskCard (topAvoidPair F x y)) := by
          simp only [Int.ofNat_eq_natCast] at hM2_le ⊢; omega
        simp only [Int.ofNat_eq_natCast] at hcol hM2_int ⊢; omega
      have hle_sum := list_sum_nat_le (maskElems P)
        (fun p => h00Count F T P p z1 z2 + x11Count F T P p z1 z2 + (avoidG F T P z2).length)
        (fun p => apCount F T P p z1 + maskCard T) hpt
      simp only [list_sum_nat_add, list_sum_nat_const] at hle_sum
      have h1 := Int.ofNat_le.mpr hle_sum
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h1 ⊢
      rw [Int.mul_sub]; omega
    let A0_val : Int := Int.ofNat (avoidG F T P z1).length + Int.ofNat t - Int.ofNat (layerG F T P).length - Int.ofNat (maskCard U) - 1
    have hdisj_pf : b12 = true ∨ b21 = true →
        Int.ofNat (maskCard P) * (Int.ofNat (maskCard T) - Int.ofNat L) -
          Int.ofNat ((maskElems P).map (fun p => h00Count F T P p z1 z2)).sum ≥ 0 ∨
        Int.ofNat (maskCard P) * (Int.ofNat (maskCard T) + A0_val + 1) -
          2 * Int.ofNat ((maskElems P).map (fun p => h00Count F T P p z1 z2)).sum ≥ 0 := fun hbor => by
      have hp_ub : ∀ p ∈ maskElems P,
          Int.ofNat (h00Count F T P p z1 z2) ≤ Int.ofNat (maskCard T) - Int.ofNat L ∨
          2 * Int.ofNat (h00Count F T P p z1 z2) ≤ Int.ofNat (maskCard T) + A0_val + 1 := fun p hp => by
        have hpP := mem_maskElems.mp hp
        by_cases h00_le1 : h00Count F T P p z1 z2 ≤ 1
        · left; simp only [Int.ofNat_eq_natCast]; omega
        · have h00_ge2 : h00Count F T P p z1 z2 ≥ 2 := by omega
          let Hp00 := (layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A)
          have hHp00_ne : Hp00 ≠ [] := fun hem => by
            have : h00Count F T P p z1 z2 = 0 := by change Hp00.length = 0; rw [hem]; rfl
            omega
          have hHp00_H2 : HeightAtMost Hp00 2 := by
            rcases hbor with hb12t | hb21t
            · have h2 := hp00_height2 hF hlen hle hxK hyK hne hnonfull hpP hz2T hz1T hb12t
              intro c hc hch; apply h2 c (fun A hA => by
                have h1 := List.mem_filter.mp (hc A hA)
                have hb' := (Bool.and_eq_true _ _).mp h1.2
                exact List.mem_filter.mpr ⟨h1.1, by simp [hb'.1, hb'.2]⟩) hch
            · exact hp00_height2 hF hlen hle hxK hyK hne hnonfull hpP hz1T hz2T hb21t
          have hHp00_uc : UnionClosed Hp00 := fun A hA B hB => by
            have hA1 := List.mem_filter.mp hA; have hB1 := List.mem_filter.mp hB
            have hA2 := List.mem_filter.mp hA1.1; have hB2 := List.mem_filter.mp hB1.1
            have hAz := (Bool.and_eq_true _ _).mp hA1.2; have hBz := (Bool.and_eq_true _ _).mp hB1.2
            have hAB1 : memBit z1 (A ||| B) = false := by
              rw [memBit_or, show memBit z1 A = false by simpa using hAz.1, show memBit z1 B = false by simpa using hBz.1]; rfl
            have hAB2 : memBit z2 (A ||| B) = false := by
              rw [memBit_or, show memBit z2 A = false by simpa using hAz.2, show memBit z2 B = false by simpa using hBz.2]; rfl
            have hneT : (A ||| B) ≠ T := fun heq => by rw [heq, hz1T] at hAB1; cases hAB1
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hH_uc p A hA2.1 B hB2.1, bne_iff_ne.mpr hneT⟩, by simp [hAB1, hAB2]⟩
          have hlen_Bmax := lem_h2_count ((hH_nd p).filter _ |>.filter _) hHp00_ne hHp00_uc hHp00_H2
          let Bmax := unionAll Hp00
          have hBmax_mem : Bmax ∈ Hp00 := unionAll_mem hHp00_ne hHp00_uc
          have hBmax_1 := List.mem_filter.mp hBmax_mem
          have hBmax_H := ((hH_iff p hpP Bmax).mp (List.mem_filter.mp hBmax_1.1).1).1
          have hBmax_z1 : memBit z1 Bmax = false := by simpa using ((Bool.and_eq_true _ _).mp hBmax_1.2).1
          have hBmax_z2 : memBit z2 Bmax = false := by simpa using ((Bool.and_eq_true _ _).mp hBmax_1.2).2
          have hj_lb : ∀ j : Nat, j < L → memBit (zs.getD j 0) Bmax = true →
              Int.ofNat (h00Count F T P p z1 z2) - 1 ≤ A0_val + Int.ofNat j := fun j hjL hjB => by
            have hap_ge := hp00_elem_ap_ge (hH_nd p) (hH_uc p) hz1T hHp00_H2 hHp00_ne hjB
            have hzjT : memBit (zs.getD j 0) T = true :=
              mem_maskElems.mp ((hzs_mem _).mp (getD_mem_of_lt 0 (by omega)))
            have hfid_j := layer_freq_id hF hlen hle hxK hyK hne hnonfull hzjT
            have herr_j := errTCount_zs_le hF hle hTU rfl zs hzs_mem hzs_pw hzs_nd (i := j) (by omega)
            have hfj := hz_notK _ hzjT
            have hs_j : (avoidG F T P (zs.getD j 0)).length = (avoidG F T P z1).length := by rw [hprefix j hjL]
            have hap_sum_le : apCount F T P p (zs.getD j 0) ≤
                ((maskElems P).map (fun q => apCount F T P q (zs.getD j 0))).sum :=
              elem_le_list_sum hp (fun q => apCount F T P q (zs.getD j 0))
            dsimp only at hfid_j
            dsimp only [A0_val, U, T, P, z1] at hfid_j hs_j hap_ge hap_sum_le herr_j ⊢
            simp only [Int.ofNat_eq_natCast] at hfid_j hap_ge hap_sum_le hs_j hfj herr_j ⊢
            omega
          by_cases hgap : Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1 ≤ 0
          · right
            have hdisj_z : ∀ u ∈ ([z1, z2] : List Nat), u ∈ maskElems T ∧ u ∉ maskElems Bmax := fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact ⟨mem_maskElems.mpr hz1T, fun h => by rw [mem_maskElems.mp h] at hBmax_z1; cases hBmax_z1⟩
              · exact ⟨mem_maskElems.mpr hz2T, fun h => by rw [mem_maskElems.mp h] at hBmax_z2; cases hBmax_z2⟩
            have hcat_nd : (maskElems Bmax ++ [z1, z2]).Nodup :=
              List.nodup_append.mpr ⟨maskElems_nodup Bmax, by simp [hzne], fun u hu1 v hv2 heq => by
                subst heq; exact (hdisj_z u hv2).2 hu1⟩
            have hcat_len := nodup_length_le_of_subset hcat_nd fun u hu => by
              rcases List.mem_append.mp hu with h1 | h2
              · exact mem_maskElems.mpr (subsetMask_iff.mp hBmax_H u (mem_maskElems.mp h1))
              · exact (hdisj_z u h2).1
            simp only [List.length_append, List.length_cons, List.length_nil] at hcat_len
            have hB_card : (maskElems Bmax).length = maskCard Bmax := rfl
            have hT_card : (maskElems T).length = maskCard T := rfl
            rw [hB_card, hT_card] at hcat_len
            have hlen_Bmax' : h00Count F T P p z1 z2 ≤ maskCard Bmax + 1 := hlen_Bmax
            dsimp only [A0_val] at hgap ⊢
            simp only [Int.ofNat_eq_natCast] at hgap ⊢; omega
          · have hgap_pos : Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1 ≥ 1 := by omega
            let k_excl := min L (Int.toNat (Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1))
            have hk_le_L : k_excl ≤ L := Nat.min_le_left _ _
            let Z_ex := (List.range k_excl).map (fun j => zs.getD j 0) ++ [z2]
            have hZ_ex_nd : Z_ex.Nodup := by
              have hnd_r := List.nodup_range (n := k_excl)
              have hmap_nd : ((List.range k_excl).map (fun j => zs.getD j 0)).Nodup :=
                nodup_map_of_injOn hnd_r fun j1 hj1 j2 hj2 heq =>
                  Classical.byContradiction fun hne_j =>
                    nodup_getD_ne hzs_nd 0 hne_j (by rw [List.mem_range] at hj1; omega)
                      (by rw [List.mem_range] at hj2; omega) heq
              refine List.nodup_append.mpr ⟨hmap_nd, by simp, fun u hu1 v hv2 heq => ?_⟩
              simp only [List.mem_singleton] at hv2; subst hv2; subst heq
              obtain ⟨j, hj, hju⟩ := List.mem_map.mp hu1
              rw [List.mem_range] at hj
              exact nodup_getD_ne hzs_nd 0 (by omega) (by omega) hL_lt hju
            have hdisj_ex : ∀ u ∈ Z_ex, u ∈ maskElems T ∧ u ∉ maskElems Bmax := fun u hu => by
              rcases List.mem_append.mp hu with h1 | h2
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
                rw [List.mem_range] at hj
                have hjL : j < L := by omega
                have hmem_T : zs.getD j 0 ∈ maskElems T := (hzs_mem _).mp (getD_mem_of_lt 0 (by omega))
                refine ⟨hmem_T, fun hmem_B => ?_⟩
                have hlb := hj_lb j hjL (mem_maskElems.mp hmem_B)
                have hjk : j < Int.toNat (Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1) :=
                  Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
                dsimp only [A0_val] at hlb hjk; simp only [Int.ofNat_eq_natCast] at hlb hjk; omega
              · simp only [List.mem_singleton] at h2; subst h2
                exact ⟨mem_maskElems.mpr hz2T, fun h => by rw [mem_maskElems.mp h] at hBmax_z2; cases hBmax_z2⟩
            have hcat_nd : (maskElems Bmax ++ Z_ex).Nodup :=
              List.nodup_append.mpr ⟨maskElems_nodup Bmax, hZ_ex_nd, fun u hu1 v hv2 heq => by
                subst heq; exact (hdisj_ex u hv2).2 hu1⟩
            have hcat_len := nodup_length_le_of_subset hcat_nd fun u hu => by
              rcases List.mem_append.mp hu with h1 | h2
              · exact mem_maskElems.mpr (subsetMask_iff.mp hBmax_H u (mem_maskElems.mp h1))
              · exact (hdisj_ex u h2).1
            simp only [Z_ex, List.length_append, List.length_map, List.length_range,
              List.length_cons, List.length_nil] at hcat_len
            have hB_card : (maskElems Bmax).length = maskCard Bmax := rfl
            have hT_card : (maskElems T).length = maskCard T := rfl
            rw [hB_card, hT_card] at hcat_len
            have hlen_Bmax' : h00Count F T P p z1 z2 ≤ maskCard Bmax + 1 := hlen_Bmax
            have hle_sum_B : h00Count F T P p z1 z2 + k_excl ≤ maskCard T := by omega
            dsimp only [U, T, P] at hle_sum_B
            by_cases hgeL : Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1 ≥ Int.ofNat L
            · have hk_eq : k_excl = L := by
                dsimp only [k_excl]
                exact Nat.min_eq_left (by dsimp only [A0_val] at hgeL ⊢; simp only [Int.ofNat_eq_natCast] at hgeL ⊢; omega)
              rw [hk_eq] at hle_sum_B
              left; dsimp only [U, T, P]; simp only [Int.ofNat_eq_natCast]; omega
            · have hk_eq : Int.ofNat k_excl = Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1 := by
                have hk_min : k_excl = Int.toNat (Int.ofNat (h00Count F T P p z1 z2) - A0_val - 1) := by
                  dsimp only [k_excl]
                  exact Nat.min_eq_right (by dsimp only [A0_val] at hgeL ⊢; simp only [Int.ofNat_eq_natCast] at hgeL ⊢; omega)
                rw [hk_min]; dsimp only [A0_val] at hgap_pos ⊢; simp only [Int.ofNat_eq_natCast] at hgap_pos ⊢; omega
              right; dsimp only [U, T, P, A0_val] at hk_eq ⊢; simp only [Int.ofNat_eq_natCast] at hk_eq ⊢; omega
      by_cases hcmp : 2 * (Int.ofNat (maskCard T) - Int.ofNat L) ≥ Int.ofNat (maskCard T) + A0_val + 1
      · left
        have hpt : ∀ p ∈ maskElems P, h00Count F T P p z1 z2 ≤ maskCard T - L := fun p hp => by
          rcases hp_ub p hp with h1 | h2
          · simp only [Int.ofNat_eq_natCast] at h1 ⊢; omega
          · dsimp only [A0_val] at h2 hcmp; simp only [Int.ofNat_eq_natCast] at h2 hcmp ⊢; omega
        have hsum := list_sum_nat_le (maskElems P) (fun p => h00Count F T P p z1 z2)
          (fun _ => maskCard T - L) hpt
        rw [list_sum_nat_const] at hsum
        have h1 := Int.ofNat_le.mpr hsum
        have hP_card : (maskElems P).length = maskCard P := rfl
        rw [hP_card] at h1
        simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at h1 ⊢
        have hsub_cast : (↑(maskCard T - L) : Int) = ↑(maskCard T) - ↑L := by dsimp only [L, m] at *; omega
        rw [hsub_cast] at h1; omega
      · right
        have hB_pos : Int.ofNat (maskCard T) + A0_val + 1 ≥ 0 := by
          simp only [Int.ofNat_eq_natCast] at hcmp ⊢; omega
        let B_nat := Int.toNat (Int.ofNat (maskCard T) + A0_val + 1)
        have hB_eq : (↑B_nat : Int) = ↑(maskCard T) + A0_val + 1 := by
          dsimp only [B_nat]; simp only [Int.ofNat_eq_natCast] at hB_pos ⊢; omega
        have hpt : ∀ p ∈ maskElems P, h00Count F T P p z1 z2 + h00Count F T P p z1 z2 ≤ B_nat := fun p hp => by
          have hp_le := hp_ub p hp
          apply Int.ofNat_le.mp
          simp only [Int.natCast_add]
          rw [hB_eq]
          rcases hp_le with h1 | h2
          · simp only [Int.ofNat_eq_natCast] at h1 hcmp ⊢; omega
          · simp only [Int.ofNat_eq_natCast] at h2 ⊢; omega
        have hsum := list_sum_nat_le (maskElems P)
          (fun p => h00Count F T P p z1 z2 + h00Count F T P p z1 z2) (fun _ => B_nat) hpt
        rw [list_sum_nat_add, list_sum_nat_const] at hsum
        have h1 := Int.ofNat_le.mpr hsum
        have hP_card : (maskElems P).length = maskCard P := rfl
        rw [hP_card] at h1
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h1 ⊢
        rw [hB_eq] at h1; omega
    have hstate_eq := thm_s_ind_forces_eq
      { k := Int.ofNat (maskCard P)
        r := Int.ofNat (maskCard T)
        L := Int.ofNat L
        n := Int.ofNat (maskCard U)
        t := Int.ofNat t
        g := Int.ofNat (layerG F T P).length
        d1 := Int.ofNat t - Int.ofNat (freq F z1)
        d2 := Int.ofNat t - Int.ofNat (freq F z2)
        A0 := A0_val
        M1 := Int.ofNat (maskCard M1_mask)
        s1 := Int.ofNat (avoidG F T P z1).length
        s2 := Int.ofNat (avoidG F T P z2).length
        bw1 := Int.ofNat (bwCount F T P z1)
        bw2 := Int.ofNat (bwCount F T P z2)
        sum_dp := Int.ofNat ((maskElems P).map (fun p => t - freq F p)).sum
        err2 := Int.ofNat (errTCount F T z2)
        sa1 := Int.ofNat ((maskElems P).map (fun p => apCount F T P p z1)).sum
        sa2 := Int.ofNat ((maskElems P).map (fun p => apCount F T P p z2)).sum
        sx11 := Int.ofNat ((maskElems P).map (fun p => x11Count F T P p z1 z2)).sum
        sh00 := Int.ofNat ((maskElems P).map (fun p => h00Count F T P p z1 z2)).sum
        b12 := b12
        b21 := b21
        hL := by simp only [Int.ofNat_eq_natCast]; omega
        hrL := by simp only [Int.ofNat_eq_natCast]; omega
        htg := by simp only [Int.ofNat_eq_natCast]; omega
        hd1 := by have := hz_notK z1 hz1T; simp only [Int.ofNat_eq_natCast]; omega
        hd2 := by have := hz_notK z2 hz2T; simp only [Int.ofNat_eq_natCast]; omega
        hM1 := Int.natCast_nonneg _
        hs1 := Int.natCast_nonneg _
        hs2 := Int.natCast_nonneg _
        hbw1 := Int.natCast_nonneg _
        hbw2 := Int.natCast_nonneg _
        hsum_dp := Int.natCast_nonneg _
        herr2 := Int.natCast_nonneg _
        hsa1 := Int.natCast_nonneg _
        hsa2 := Int.natCast_nonneg _
        hsx11 := Int.natCast_nonneg _
        hsh00 := Int.natCast_nonneg _
        hm1_ub := by simp only [Int.ofNat_eq_natCast]; omega
        herr_ub := by simp only [Int.ofNat_eq_natCast]; omega
        heq_n := by simp only [Int.ofNat_eq_natCast]; omega
        heq_a0 := by dsimp only [A0_val]; omega
        heq_i1 := by
          dsimp only [U, T, P] at hfid1 ⊢; rw [herr1] at hfid1
          simp only [Int.ofNat_eq_natCast] at hfid1 ⊢; omega
        heq_i2 := by
          dsimp only [U, T, P] at hfid2 ⊢
          simp only [Int.ofNat_eq_natCast] at hfid2 ⊢; omega
        heq_ih := by
          dsimp only [U, T, P] at hsum_ie ⊢
          have hP_card : (maskElems (sdiffMask (unionAll F) (topAvoidPair F x y))).length =
              maskCard (sdiffMask (unionAll F) (topAvoidPair F x y)) := rfl
          rw [hP_card] at hsum_ie
          simp only [Int.ofNat_eq_natCast] at hsum_ie ⊢; omega
        hb21 := fun hb => by
          have h := hb21_pf hb
          have hP_card : (maskElems P).length = maskCard P := rfl
          rw [hP_card] at h; dsimp only [M1_mask, T, P] at h ⊢; omega
        hb12 := fun hb => by
          have h := hb12_pf hb
          have hP_card : (maskElems P).length = maskCard P := rfl
          rw [hP_card] at h; dsimp only [T, P] at h ⊢; omega
        hdisj := hdisj_pf
        hs1_zero := fun hs => by
          have hs0 : (avoidG F T P z1).length = 0 := by simp only [Int.ofNat_eq_natCast] at hs; omega
          have hem : avoidG F T P z1 = [] := List.eq_nil_of_length_eq_zero hs0
          dsimp only [b21, M1_mask]; rw [hem]; exact memBit_zero z2
        hb21_not1 := fun hb21t hb12f => by
          have hle1 := avoidG_s_le_1_ext hG_nd hG_uc hT_G hG_H3 hG_iff hz2T hz1T hb12f hb21t
          simp only [Int.ofNat_eq_natCast]; omega
        hb12_not1 := fun hb12t hb21f => by
          have hle1 := avoidG_s_le_1_ext hG_nd hG_uc hT_G hG_H3 hG_iff hz1T hz2T hb21f hb12t
          simp only [Int.ofNat_eq_natCast]; omega }
      (by dsimp only [U, T, P] at hk4 ⊢; simp only [Int.ofNat_eq_natCast]; omega)
    obtain ⟨hb12f_raw, hb21f_raw⟩ := hstate_eq
    have hb12f : b12 = false := hb12f_raw
    have hb21f : b21 = false := hb21f_raw
    have hav_eq : avoidG F T P z2 = avoidG F T P z1 := by
      dsimp only [avoidG]; apply List.filter_congr; intro A hA
      cases hz1A : memBit z1 A with
      | false =>
        have hmem1 : A ∈ avoidG F T P z1 := List.mem_filter.mpr ⟨hA, by simp [hz1A]⟩
        have hz2A : memBit z2 A = false := Bool.eq_false_iff.mpr fun h => by
          have h1 : memBit z2 M1_mask = true := by rw [memBit_unionAll, List.any_eq_true]; exact ⟨A, hmem1, h⟩
          change b21 = true at h1; rw [hb21f] at h1; cases h1
        simp [hz2A]
      | true =>
        cases hz2A : memBit z2 A with
        | true => simp
        | false =>
          have hmem2 : A ∈ avoidG F T P z2 := List.mem_filter.mpr ⟨hA, by simp [hz2A]⟩
          have h1 : memBit z1 M2_mask = true := by rw [memBit_unionAll, List.any_eq_true]; exact ⟨A, hmem2, hz1A⟩
          change b12 = true at h1; rw [hb12f] at h1; cases h1
    refine List.all_eq_true.mpr fun j hj => ?_
    rw [List.mem_range] at hj
    by_cases hjL : j < L
    · exact beq_iff_eq.mpr (hprefix j hjL)
    · have hj_eq : j = L := by omega
      subst hj_eq; exact beq_iff_eq.mpr hav_eq
  refine thm_pillar1_nonfull_extinction m (layerG F T P).length eqStep
    (by dsimp only [U, T, P] at hg_ge_n hn_eq hr4 hk4 ⊢; omega) hstep0 hind ?_
  intro hall
  have hall_u : ∀ u, memBit u T = true → avoidG F T P u = avoidG F T P (zs.getD 0 0) := fun u huT => by
    obtain ⟨j, hj, hju⟩ := exists_getD_eq ((hzs_mem u).mpr (mem_maskElems.mpr huT))
    have h1 := List.all_eq_true.mp (hall j (by omega)) j (List.mem_range.mpr (by omega))
    rw [← hju]; exact beq_iff_eq.mp h1
  have hav0_nil : avoidG F T P (zs.getD 0 0) = [] := by
    by_cases hem : avoidG F T P (zs.getD 0 0) = []
    · exact hem
    · exfalso
      obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil (l := avoidG F T P (zs.getD 0 0)) hem
      have hAG := ((hG_iff A).mp (List.mem_filter.mp hA).1)
      have hA0 : A = 0 := mask_ext.mp fun u => by
        rw [memBit_zero]
        by_cases huT : memBit u T = true
        · have hAu : A ∈ avoidG F T P u := hall_u u huT ▸ hA
          simpa using (List.mem_filter.mp hAu).2
        · exact Bool.eq_false_iff.mpr fun h => huT (subsetMask_iff.mp hAG.1 u h)
      exact hF.1.1.2.2.1 (hA0 ▸ hAG.2)
  have hG_sub : ∀ A ∈ layerG F T P, A ∈ ([T] : List Nat) := fun A hA => List.mem_singleton.mpr
    (Classical.byContradiction fun hneT => by
      have hAT := ((hG_iff A).mp hA).1
      have hex_u : ∃ u, memBit u T = true ∧ memBit u A = false := Classical.byContradiction fun hno =>
        hneT (mask_ext.mp fun u => by
          by_cases huT : memBit u T = true
          · cases huA : memBit u A with
            | true => rw [huT]
            | false => exact False.elim (hno ⟨u, huT, huA⟩)
          · exact (Bool.eq_false_iff.mpr fun h => huT (subsetMask_iff.mp hAT u h)).trans
              (Bool.eq_false_iff.mpr huT).symm)
      obtain ⟨u, huT, huA⟩ := hex_u
      have hAu : A ∈ avoidG F T P u := List.mem_filter.mpr ⟨hA, by simp [huA]⟩
      rw [hall_u u huT, hav0_nil] at hAu; cases hAu)
  have hG_len1 : (layerG F T P).length = 1 := by
    have hle1 := nodup_length_le_of_subset hG_nd hG_sub
    have hge1 : 1 ≤ (layerG F T P).length := by cases hG : layerG F T P with
      | nil => rw [hG] at hT_G; cases hT_G
      | cons _ _ => simp
    simp at hle1; omega
  exact hG_len1

theorem thm_all_pairs_full_top {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y) :
    topAvoidPair F x y = sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)) :=
  Classical.byContradiction fun hnf => by
    obtain ⟨a, b, haK, hbK, hneab, hnfab, hmin⟩ :=
      exists_min_nonfull_pair hF hlen hle ⟨x, y, hxK, hyK, hne, hnf⟩
    exact min_nonfull_pair_false hF hlen hle haK hbK hneab hnfab hmin

end FranklHeight5
