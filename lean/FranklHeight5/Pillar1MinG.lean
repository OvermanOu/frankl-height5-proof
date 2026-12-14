import FranklHeight5.Pillar1Freq

/-!
# Pillar 1 Min-g Nonfull Pair: `all_FT` and `m = 0` (`T ∩ K = empty`)

Proves:
- `exists_min_nonfull_pair`: picks a critical nonfull pair `(x, y)` minimizing `|(avoidPair F x y)|`
- `lem_p1_all_ft`: every `(p, z0) ∈ (P ∩ K) × (T ∩ K)` has full topavoid (`prop_s_ft_contradiction`)
- `lem_p1_m_eq_0`: `(T &&& K) = 0` and `maskCard P ≥ 4` (`prop_s_m1_contradiction`)
-/

namespace FranklHeight5

private def prodPairsMinG (L1 L2 : List Nat) : List (Nat × Nat) :=
  match L1 with
  | [] => []
  | u :: us => L2.map (fun v => (u, v)) ++ prodPairsMinG us L2

private theorem mem_prodPairsMinG {L1 L2 : List Nat} {p : Nat × Nat} :
    p ∈ prodPairsMinG L1 L2 ↔ p.1 ∈ L1 ∧ p.2 ∈ L2 := by
  induction L1 with
  | nil => simp [prodPairsMinG]
  | cons u us ih =>
    simp only [prodPairsMinG, List.mem_append, List.mem_map, List.mem_cons, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, hv⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨(rfl | h1), h2⟩
      · exact Or.inl ⟨p.2, h2, by cases p; rfl⟩
      · exact Or.inr ⟨h1, h2⟩

theorem exists_min_nonfull_pair {F : Family} (_hF : MinimalCounterexample 5 F)
    {t : Nat} (_hlen : F.length = 2 * t) (_hle : ∀ w, freq F w ≤ t)
    (hex : ∃ x0 y0, memBit x0 (critMask F t) = true ∧ memBit y0 (critMask F t) = true ∧
      x0 ≠ y0 ∧ topAvoidPair F x0 y0 ≠ sdiffMask (unionAll F) ((1 <<< x0) ||| (1 <<< y0))) :
    ∃ x y, memBit x (critMask F t) = true ∧ memBit y (critMask F t) = true ∧
      x ≠ y ∧ topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)) ∧
      (∀ a b, memBit a (critMask F t) = true → memBit b (critMask F t) = true → a ≠ b →
        topAvoidPair F a b ≠ sdiffMask (unionAll F) ((1 <<< a) ||| (1 <<< b)) →
        (avoidPair F x y).length ≤ (avoidPair F a b).length) := by
  let K := critMask F t
  let U := unionAll F
  let L := (prodPairsMinG (maskElems K) (maskElems K)).filter (fun p =>
    (p.1 != p.2) && (topAvoidPair F p.1 p.2 != sdiffMask U ((1 <<< p.1) ||| (1 <<< p.2))))
  rcases hex with ⟨x0, y0, hx0, hy0, hne0, hnf0⟩
  have hx0y0_mem : (x0, y0) ∈ L := by
    rw [List.mem_filter, mem_prodPairsMinG]
    exact ⟨⟨mem_maskElems.mpr hx0, mem_maskElems.mpr hy0⟩, by dsimp only [U]; simp [hne0, hnf0]⟩
  have hneL : L ≠ [] := fun hem => by rw [hem] at hx0y0_mem; cases hx0y0_mem
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_min⟩ := exists_min_pair_nat L hneL (fun p => (avoidPair F p.1 p.2).length)
  rw [List.mem_filter, mem_prodPairsMinG] at hxy_mem
  simp only [Bool.and_eq_true, bne_iff_ne] at hxy_mem
  refine ⟨x, y, mem_maskElems.mp hxy_mem.1.1, mem_maskElems.mp hxy_mem.1.2,
    hxy_mem.2.1, hxy_mem.2.2, fun a b ha hb hneab hnfab => ?_⟩
  have hab_mem : (a, b) ∈ L := by
    rw [List.mem_filter, mem_prodPairsMinG]
    exact ⟨⟨mem_maskElems.mpr ha, mem_maskElems.mpr hb⟩, by dsimp only [U]; simp [hneab, hnfab]⟩
  exact hxy_min (a, b) hab_mem

theorem lem_p1_all_ft {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    (hmin : ∀ a b, memBit a (critMask F t) = true → memBit b (critMask F t) = true → a ≠ b →
      topAvoidPair F a b ≠ sdiffMask (unionAll F) ((1 <<< a) ||| (1 <<< b)) →
      (avoidPair F x y).length ≤ (avoidPair F a b).length) :
    let U := unionAll F
    let T := topAvoidPair F x y
    let P := sdiffMask U T
    let K := critMask F t
    ∀ p z0, memBit p (P &&& K) = true → memBit z0 (T &&& K) = true →
      topAvoidPair F p z0 = sdiffMask U ((1 <<< p) ||| (1 <<< z0)) := by
  intro U T P K p z0 hpPK hz0TK
  exact Classical.byContradiction fun hnf_pz => by
    rw [memBit_and] at hpPK hz0TK
    obtain ⟨hpP, hpK⟩ := (Bool.and_eq_true _ _).mp hpPK
    obtain ⟨hz0T, hz0K⟩ := (Bool.and_eq_true _ _).mp hz0TK
    have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
    have hk3 : maskCard P ≥ 3 := hdim.1
    have hr4 : maskCard T ≥ 4 := hdim.2.1
    have hg_eq : (layerG F T P).length = (avoidPair F x y).length := hdim.2.2.2.1
    have htg1 : t - (layerG F T P).length ≥ 1 := hdim.2.2.2.2.2.1
    have hG_nd : (layerG F T P).Nodup := hdim.2.2.2.2.2.2.1
    have hH_nd := hdim.2.2.2.2.2.2.2.1 p
    have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTP_or : (T ||| P) = U := hdim.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hpz_ne : p ≠ z0 := fun heq => by
      subst heq; have h1 := congrArg (memBit p) hTP_disj
      rw [memBit_and, hz0T, hpP, memBit_zero] at h1; cases h1
    have hg_le_ap : (layerG F T P).length ≤ (avoidPair F p z0).length :=
      hg_eq ▸ hmin p z0 hpK hz0K hpz_ne hnf_pz
    have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
    have htraces := (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).2
    have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
    have hT_H := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpP
    have hfreq_p : (layerG F T P).length + (layerH F T P p).length + freq F p = 2 * t := htr.1 p hpP
    have hfp : freq F p = t := ((memBit_critMask_iff F t p).mp hpK).2
    have hH_len : (layerHMinus F T P p).length + 1 = (layerH F T P p).length := by
      have hsp := length_filter_add_not (layerH F T P p) (fun A => A != T)
      have h1 : ((layerH F T P p).filter (fun A => !(A != T))).length = 1 := by
        have hiff : ∀ A, A ∈ (layerH F T P p).filter (fun A => !(A != T)) ↔ A ∈ ([T] : List Nat) := fun A => by
          simp only [List.mem_filter, List.mem_singleton]
          exact ⟨fun h => by simpa using h.2, fun h => by subst h; exact ⟨hT_H, by simp⟩⟩
        simpa using nodup_length_eq_of_iff (hH_nd.filter _) (by simp) hiff
      dsimp only [layerHMinus]; omega
    let ap := avoidPair F p z0
    let apG := ap.filter (fun A => (A &&& P) == 0)
    let apH := ap.filter (fun A => !((A &&& P) == 0))
    have hap_split := length_filter_add_not ap (fun A => (A &&& P) == 0)
    have hap_nd : ap.Nodup := hF.1.1.1.filter _
    have hapG_le : apG.length ≤ (avoidG F T P z0).length := by
      apply nodup_length_le_of_subset (hap_nd.filter _)
      intro A hA
      have hA1 := List.mem_filter.mp hA
      have hA_ap := List.mem_filter.mp hA1.1
      have hAP : (A &&& P) = 0 := by simpa using hA1.2
      have hz0A : memBit z0 A = false := by simpa using ((Bool.and_eq_true _ _).mp hA_ap.2).2
      have hAT : subsetMask A T = true := by
        have hAU := subset_unionAll hA_ap.1
        rw [show unionAll F = U from rfl] at hAU
        rw [subsetMask_iff]; intro w hw
        have hwU := subsetMask_iff.mp hAU w hw
        rw [← hTP_or, memBit_or] at hwU
        rcases (Bool.or_eq_true _ _).mp hwU with hwT | hwP
        · exact hwT
        · have h1 := congrArg (memBit w) hAP; rw [memBit_and, hw, hwP, memBit_zero] at h1; cases h1
      exact List.mem_filter.mpr ⟨(hG_iff A).mpr ⟨hAT, hA_ap.1⟩, by simp [hz0A]⟩
    let Hm0 := (layerHMinus F T P p).filter (fun S => !memBit z0 S)
    have hapH_le : apH.length ≤ Hm0.length := by
      have hapH_trace : ∀ A ∈ apH, (A &&& P) = sdiffMask P (1 <<< p) := fun A hA => by
        have hA1 := List.mem_filter.mp hA
        have hA_ap := List.mem_filter.mp hA1.1
        have hpA : memBit p A = false := by simpa using ((Bool.and_eq_true _ _).mp hA_ap.2).1
        have hAP_ne0 : (A &&& P) ≠ 0 := by simpa using hA1.2
        rcases htraces A hA_ap.1 with h0 | ⟨q, _, hqeq⟩ | hPeq
        · exact False.elim (hAP_ne0 h0)
        · have hqp : q = p := Classical.byContradiction fun hne_qp => by
            have h1 := congrArg (memBit p) hqeq
            rw [memBit_and, hpA, Bool.false_and, memBit_sdiffMask, memBit_one_shiftLeft, hpP,
              beq_false_of_ne (Ne.symm hne_qp)] at h1
            simp at h1
          subst hqp; exact hqeq
        · have h1 := congrArg (memBit p) hPeq; rw [memBit_and, hpA, Bool.false_and, hpP] at h1; cases h1
      apply card_le_of_injOn (f := fun A => A &&& T) (hap_nd.filter _)
      · intro A hA
        have hAP := hapH_trace A hA
        have hA_ap := List.mem_filter.mp (List.mem_filter.mp hA).1
        have hz0A : memBit z0 A = false := by simpa using ((Bool.and_eq_true _ _).mp hA_ap.2).2
        have hz0AT : memBit z0 (A &&& T) = false := by rw [memBit_and, hz0A, Bool.false_and]
        have hneT : (A &&& T) ≠ T := fun heq => by
          have h1 := congrArg (memBit z0) heq; rw [hz0AT, hz0T] at h1; cases h1
        have hmemH : (A &&& T) ∈ layerH F T P p :=
          List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA_ap.1, beq_iff_eq.mpr hAP⟩, rfl⟩
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hmemH, by simp [hneT]⟩, by simp [hz0AT]⟩
      · intro A1 hA1 A2 hA2 heqT
        have hP1 := hapH_trace A1 hA1
        have hP2 := hapH_trace A2 hA2
        have hU1 := subset_unionAll (List.mem_filter.mp (List.mem_filter.mp hA1).1).1
        have hU2 := subset_unionAll (List.mem_filter.mp (List.mem_filter.mp hA2).1).1
        apply mask_ext.mp; intro w
        by_cases hwT : memBit w T = true
        · have h := congrArg (memBit w) heqT; rw [memBit_and, memBit_and, hwT, Bool.and_true, Bool.and_true] at h; exact h
        · have hwTf : memBit w T = false := Bool.eq_false_iff.mpr hwT
          by_cases hwP : memBit w P = true
          · have h := congrArg (memBit w) (hP1.trans hP2.symm)
            rw [memBit_and, memBit_and, hwP, Bool.and_true, Bool.and_true] at h; exact h
          · have hwPf : memBit w P = false := Bool.eq_false_iff.mpr hwP
            have hwUf : memBit w U = false := by
              have h := congrArg (memBit w) hTP_or; rw [memBit_or, hwTf, hwPf] at h; exact h.symm
            have h1 : memBit w A1 = false := Bool.eq_false_iff.mpr fun h => by
              have := subsetMask_iff.mp hU1 w h; rw [show unionAll F = U from rfl] at this; rw [hwUf] at this; cases this
            have h2 : memBit w A2 = false := Bool.eq_false_iff.mpr fun h => by
              have := subsetMask_iff.mp hU2 w h; rw [show unionAll F = U from rfl] at this; rw [hwUf] at this; cases this
            rw [h1, h2]
    have hs0_le : (avoidG F T P z0).length ≤ maskCard T :=
      (avoidG_len_le hG_nd htr.2.2.2.2.1 htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hG_iff hz0T).2.1
    have hw_ge := (lem_p1_n32a_coatoms_in_W hF hlen hle hxK hyK hne hnonfull).2
    change (layerW F T P).length ≥ maskCard T + 1 at hw_ge
    have hsd_ge : ((maskElems P).map (fun q => Int.ofNat t - Int.ofNat (freq F q))).sum ≥ 0 := by
      have h0 := list_sum_map_const (maskElems P) (0 : Int)
      have hle_sum := list_sum_map_le (maskElems P) (fun _ => (0 : Int))
        (fun q => Int.ofNat t - Int.ofNat (freq F q))
        (fun q _ => by have := hle q; simp only [Int.ofNat_eq_natCast]; omega)
      rw [h0] at hle_sum; omega
    have hhm0_le : Hm0.length ≤ (layerHMinus F T P p).length := List.length_filter_le _ _
    have htr_w := htr.2.2.1
    change Int.ofNat (layerW F T P).length =
      (Int.ofNat (maskCard P) - 1) * Int.ofNat (layerG F T P).length -
      (Int.ofNat (maskCard P) - 2) * Int.ofNat t -
      ((maskElems P).map (fun q => Int.ofNat t - Int.ofNat (freq F q))).sum at htr_w
    have hweq : (Int.ofNat (maskCard P) - 1) * Int.ofNat (layerG F T P).length -
        (Int.ofNat (maskCard P) - 2) * Int.ofNat t -
        ((maskElems P).map (fun q => Int.ofNat t - Int.ofNat (freq F q))).sum -
        Int.ofNat (layerW F T P).length = 0 := by
      rw [← htr_w]; simp
    have hgpz_ge : (layerG F T P).length ≤ (avoidG F T P z0).length + Hm0.length := by
      dsimp only [ap, apG, apH] at hap_split hapG_le hapH_le hg_le_ap; omega
    exact prop_s_ft_contradiction
      (Int.ofNat (maskCard P)) (Int.ofNat (maskCard T)) (Int.ofNat t)
      (Int.ofNat (layerG F T P).length)
      (Int.ofNat ((avoidG F T P z0).length + Hm0.length))
      (Int.ofNat (avoidG F T P z0).length) (Int.ofNat Hm0.length)
      ((maskElems P).map (fun q => Int.ofNat t - Int.ofNat (freq F q))).sum
      (Int.ofNat (layerW F T P).length)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      hsd_ge hweq
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)

private theorem filter_split1 {L : List Nat} (hnd : L.Nodup) {x : Nat} (hx : x ∈ L) (f : Nat → Nat) :
    (L.map f).sum = f x + ((L.filter (fun p => p != x)).map f).sum ∧
    L.length = 1 + (L.filter (fun p => p != x)).length := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    obtain ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
    simp only [List.mem_cons] at hx
    rcases hx with hax | hxt
    · subst hax
      have hflt : t.filter (fun p => p != x) = t := by
        apply List.filter_eq_self.mpr
        intro p hp; simp only [bne_iff_ne]; intro heq; subst heq; exact hat hp
      rw [List.filter_cons, bne_self_eq_false]; simp [hflt]; omega
    · have hax : a ≠ x := fun heq => by subst heq; exact hat hxt
      obtain ⟨ih1, ih2⟩ := ih hndt hxt
      have hne_b : (a != x) = true := bne_iff_ne.mpr hax
      simp [hne_b, ih1, ih2]; omega

private theorem filter_split2 {L : List Nat} (hnd : L.Nodup) {x y : Nat}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (f : Nat → Nat) :
    (L.map f).sum = f x + f y + ((L.filter (fun p => p != x && p != y)).map f).sum ∧
    L.length = 2 + (L.filter (fun p => p != x && p != y)).length := by
  obtain ⟨hs1, hl1⟩ := filter_split1 hnd hx f
  have hy' : y ∈ L.filter (fun p => p != x) := List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr (Ne.symm hne)⟩
  obtain ⟨hs2, hl2⟩ := filter_split1 (hnd.filter _) hy' f
  rw [List.filter_filter] at hs2 hl2
  have hcongr : L.filter (fun p => (p != x) && (p != y)) = L.filter (fun p => (p != y) && (p != x)) :=
    List.filter_congr (fun _ _ => Bool.and_comm _ _)
  rw [← hcongr] at hs2 hl2; omega

private theorem avoidG_s_le_1 {F : Family} {T P : Nat} (hnd : (layerG F T P).Nodup)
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
    have hz1_B : ∃ B ∈ avoidG F T P z2, memBit z1 B = true := by
      have := hb_true; rw [memBit_unionAll, List.any_eq_true] at this; exact this
    rcases hz1_B with ⟨B, hB_mem, hz1B⟩
    have hB_G : B ∈ layerG F T P := (List.mem_filter.mp hB_mem).1
    have hz1M1 : memBit z1 M1 = false := by simpa using (List.mem_filter.mp hM1_mem).2
    have hM1_M1B : strictSubsetMask M1 (M1 ||| B) = true :=
      strictSubsetMask_iff.mpr ⟨(fun heq => by
        have h1 := congrArg (memBit z1) heq; rw [hz1M1, memBit_or, hz1B, Bool.or_true] at h1; cases h1),
        subsetMask_or_left M1 B⟩
    have hz2B : memBit z2 B = false := by simpa using (List.mem_filter.mp hB_mem).2
    have hM1B_T : strictSubsetMask (M1 ||| B) T = true :=
      strictSubsetMask_iff.mpr ⟨(fun heq => by
        have h1 := congrArg (memBit z2) heq; rw [memBit_or, hb_false, hz2B, hz2T] at h1; cases h1),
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

private theorem subset_avoid2_Qp {U T P S p z0 zstar : Nat}
    (hTU : subsetMask T U = true) (hTP_or : (T ||| P) = U) (hTP_disj : (T &&& P) = 0)
    (hST : subsetMask S T = true) (hz0S : memBit z0 S = false) (hzsS : memBit zstar S = false)
    (hpP : memBit p P = true) (hz0T : memBit z0 T = true) (hzsT : memBit zstar T = true) :
    subsetMask (S ||| sdiffMask P (1 <<< p)) (sdiffMask U ((1 <<< p) ||| (1 <<< z0) ||| (1 <<< zstar))) = true := by
  rw [subsetMask_iff]; intro w hw
  rw [memBit_sdiffMask, memBit_or, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, memBit_one_shiftLeft]
  rw [memBit_or] at hw
  rcases (Bool.or_eq_true _ _).mp hw with hwS | hwQp
  · have hwT := subsetMask_iff.mp hST w hwS
    have hwU := subsetMask_iff.mp hTU w hwT
    have hwp : w ≠ p := fun heq => by
      subst heq; have hd := congrArg (memBit w) hTP_disj; rw [memBit_and, hwT, hpP, memBit_zero] at hd; cases hd
    have hwz0 : w ≠ z0 := fun heq => by subst heq; rw [hz0S] at hwS; cases hwS
    have hwzs : w ≠ zstar := fun heq => by subst heq; rw [hzsS] at hwS; cases hwS
    simp [hwU, hwp, hwz0, hwzs]
  · rw [memBit_sdiffMask, memBit_one_shiftLeft] at hwQp
    have hwQp' := (Bool.and_eq_true _ _).mp hwQp
    have hwU : memBit w U = true := by rw [← hTP_or, memBit_or, hwQp'.1, Bool.or_true]
    have hwp : w ≠ p := by simpa using hwQp'.2
    have hwz0 : w ≠ z0 := fun heq => by
      subst heq; have hd := congrArg (memBit w) hTP_disj; rw [memBit_and, hz0T, hwQp'.1, memBit_zero] at hd; cases hd
    have hwzs : w ≠ zstar := fun heq => by
      subst heq; have hd := congrArg (memBit w) hTP_disj; rw [memBit_and, hzsT, hwQp'.1, memBit_zero] at hd; cases hd
    simp [hwU, hwp, hwz0, hwzs]

private theorem six_chain_contradiction {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    {p z0 zstar : Nat} (hpP : memBit p (sdiffMask (unionAll F) (topAvoidPair F x y)) = true)
    (hpK : memBit p (critMask F t) = true)
    (hz0T : memBit z0 (topAvoidPair F x y) = true) (hz0K : memBit z0 (critMask F t) = true)
    (hzsT : memBit zstar (topAvoidPair F x y) = true) (hzne : z0 ≠ zstar)
    (hft : topAvoidPair F p z0 = sdiffMask (unionAll F) ((1 <<< p) ||| (1 <<< z0)))
    {A1 A2 A3 : Nat} (hA1F : A1 ∈ F) (hA2F : A2 ∈ F) (hA3F : A3 ∈ F)
    (h12 : strictSubsetMask A1 A2 = true) (h23 : strictSubsetMask A2 A3 = true)
    (hA3_sub : subsetMask A3 (sdiffMask (unionAll F) ((1 <<< p) ||| (1 <<< z0) ||| (1 <<< zstar))) = true) :
    False := by
  let U := unionAll F
  let T := topAvoidPair F x y
  let P := sdiffMask U T
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpz0_ne : p ≠ z0 := fun heq => by
    subst heq; have h1 := congrArg (memBit p) hTP_disj
    rw [memBit_and, hz0T, hpP, memBit_zero] at h1; cases h1
  have hpzs_ne : p ≠ zstar := fun heq => by
    subst heq; have h1 := congrArg (memBit p) hTP_disj
    rw [memBit_and, hzsT, hpP, memBit_zero] at h1; cases h1
  have hz0U : memBit z0 U = true := subsetMask_iff.mp hTU z0 hz0T
  have hzsU : memBit zstar U = true := subsetMask_iff.mp hTU zstar hzsT
  have hpU : memBit p U = true := ((memBit_critMask_iff F t p).mp hpK).1
  have hfp : freq F p = t := ((memBit_critMask_iff F t p).mp hpK).2
  have hfz0 : freq F z0 = t := ((memBit_critMask_iff F t z0).mp hz0K).2
  have hTpz0_mem : topAvoidPair F p z0 ∈ F :=
    (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hpU hz0U hfp hfz0 hpz0_ne).1).1
  have hCp_eq : maxAvoid F p = sdiffMask U (1 <<< p) :=
    (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).1 p hpP
  have ht9 := lem_min5_t_ge_9 hF hlen
  have hCp_mem : maxAvoid F p ∈ F := maxAvoid_mem hF.1.1.2.2.2 (by have := hle p; omega)
  have hU_mem : U ∈ F := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
  have hzsU' : memBit zstar (unionAll F) = true := hzsU
  have hA3_Tpz0 : strictSubsetMask A3 (topAvoidPair F p z0) = true := by
    rw [hft, strictSubsetMask_iff]
    refine ⟨fun heq => ?_, subsetMask_iff.mpr fun w hw => ?_⟩
    · have h1 := subsetMask_iff.mp hA3_sub zstar (heq ▸ by
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, hzsU',
          beq_false_of_ne (Ne.symm hpzs_ne), beq_false_of_ne (Ne.symm hzne)]
        rfl)
      simp only [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, beq_self_eq_true, Bool.or_true,
        Bool.not_true, Bool.and_false] at h1; cases h1
    · have h1 := subsetMask_iff.mp hA3_sub w hw
      rw [memBit_sdiffMask, memBit_or, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, memBit_one_shiftLeft] at h1
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h1 ⊢
      exact ⟨h1.1, h1.2.1.1, h1.2.1.2⟩
  have hTpz0_Cp : strictSubsetMask (topAvoidPair F p z0) (maxAvoid F p) = true := by
    rw [hft, hCp_eq, strictSubsetMask_iff]
    refine ⟨fun heq => ?_, subsetMask_iff.mpr fun w hw => ?_⟩
    · have h1 := congrArg (memBit z0) heq
      dsimp only [U] at h1 hz0U
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft,
        memBit_sdiffMask, memBit_one_shiftLeft, hz0U, beq_false_of_ne (Ne.symm hpz0_ne)] at h1
      simp at h1
    · rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hw
      rw [memBit_sdiffMask, memBit_one_shiftLeft]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hw ⊢
      exact ⟨hw.1, hw.2.1⟩
  have hCp_U : strictSubsetMask (maxAvoid F p) U = true := by
    rw [hCp_eq, strictSubsetMask_iff]
    refine ⟨fun heq => ?_, subsetMask_sdiff_left U (1 <<< p)⟩
    have h1 := congrArg (memBit p) heq
    dsimp only [U] at h1 hpU
    rw [memBit_sdiffMask, memBit_one_shiftLeft, hpU] at h1; simp at h1
  have hlen6 := hF.1.2.1 [A1, A2, A3, topAvoidPair F p z0, maxAvoid F p, U]
    (fun S hS => by
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | hS
      · exact hA1F
      · exact hA2F
      · exact hA3F
      · exact hTpz0_mem
      · exact hCp_mem
      · simp at hS; subst hS; exact hU_mem)
    (StrictChain.cons h12 (StrictChain.cons h23 (StrictChain.cons hA3_Tpz0
      (StrictChain.cons hTpz0_Cp (StrictChain.cons hCp_U (StrictChain.singleton U))))))
  simp at hlen6

private theorem sum_collision_rem (P_rem : List Nat) (P : Nat)
    (hmem : ∀ p ∈ P_rem, memBit p P = true) (hlen : maskCard P = 2 + P_rem.length)
    (f1 f2 f3 : Nat → Nat) (r s : Nat)
    (hpt : ∀ p, memBit p P = true →
      Int.ofNat (f1 p) - Int.ofNat (f2 p) + Int.ofNat r - Int.ofNat s - Int.ofNat (f3 p) ≥ 0) :
    Int.ofNat (P_rem.map f1).sum - Int.ofNat (P_rem.map f2).sum +
      (Int.ofNat (maskCard P) - 2) * (Int.ofNat r - Int.ofNat s) -
      Int.ofNat (P_rem.map f3).sum ≥ 0 := by
  have hk2 : maskCard P ≥ 2 := by omega
  have h0 := list_sum_map_const P_rem (0 : Int)
  have hle_sum := list_sum_map_le P_rem (fun _ => (0 : Int))
    (fun p => Int.ofNat (f1 p) - Int.ofNat (f2 p) + (Int.ofNat r - Int.ofNat s) - Int.ofNat (f3 p))
    (fun p hp => by have := hpt p (hmem p hp); omega)
  rw [h0] at hle_sum
  have hsplit : (P_rem.map (fun p => Int.ofNat (f1 p) - Int.ofNat (f2 p) + (Int.ofNat r - Int.ofNat s) -
      Int.ofNat (f3 p))).sum =
      Int.ofNat (P_rem.map f1).sum - Int.ofNat (P_rem.map f2).sum +
      (Int.ofNat (maskCard P) - 2) * (Int.ofNat r - Int.ofNat s) -
      Int.ofNat (P_rem.map f3).sum := by
    have hconst : (P_rem.map (fun _ => Int.ofNat r - Int.ofNat s)).sum =
        (Int.ofNat (maskCard P) - 2) * (Int.ofNat r - Int.ofNat s) := by
      rw [list_sum_map_const]
      have : (P_rem.length : Int) = Int.ofNat (maskCard P) - 2 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [this]
    rw [← hconst]
    clear hmem hlen hpt h0 hle_sum hconst hk2
    induction P_rem with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, Int.ofNat_eq_natCast] at *; omega
  omega

theorem lem_p1_m_eq_0 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    (hmin : ∀ a b, memBit a (critMask F t) = true → memBit b (critMask F t) = true → a ≠ b →
      topAvoidPair F a b ≠ sdiffMask (unionAll F) ((1 <<< a) ||| (1 <<< b)) →
      (avoidPair F x y).length ≤ (avoidPair F a b).length) :
    (topAvoidPair F x y &&& critMask F t) = 0 ∧
    maskCard (sdiffMask (unionAll F) (topAvoidPair F x y)) ≥ 4 := by
  let U := unionAll F
  let T := topAvoidPair F x y
  let P := sdiffMask U T
  let K := critMask F t
  have hTK0 : (T &&& K) = 0 := Classical.byContradiction fun hTK_ne0 => by
    have hTK_ele_ne : maskElems (T &&& K) ≠ [] := fun hem => by
      have hpos := maskCard_pos_iff.mpr hTK_ne0
      unfold maskCard at hpos; rw [hem, List.length_nil] at hpos; omega
    obtain ⟨z0, hz0_mem⟩ := List.exists_mem_of_ne_nil (l := maskElems (T &&& K)) hTK_ele_ne
    have hz0TK := mem_maskElems.mp hz0_mem
    rw [memBit_and] at hz0TK
    obtain ⟨hz0T, hz0K⟩ := (Bool.and_eq_true _ _).mp hz0TK
    have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
    have hk3 : maskCard P ≥ 3 := hdim.1
    have hr4 : maskCard T ≥ 4 := hdim.2.1
    have hn_eq : maskCard U = maskCard T + maskCard P := hdim.2.2.1
    have htg1 : t - (layerG F T P).length ≥ 1 := hdim.2.2.2.2.2.1
    have hG_nd : (layerG F T P).Nodup := hdim.2.2.2.2.2.2.1
    have hH_nd := hdim.2.2.2.2.2.2.2.1
    have hxP : memBit x P = true := hdim.2.2.2.2.2.2.2.2.2.1
    have hyP : memBit y P = true := hdim.2.2.2.2.2.2.2.2.2.2.1
    have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
    have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTP_or : (T ||| P) = U := hdim.2.2.2.2.2.2.2.2.2.2.2.2.2
    have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
    have hG_uc : UnionClosed (layerG F T P) := htr.2.2.2.2.1
    have hH_uc := htr.2.2.2.2.2.1
    have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
    have hH_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hT_G := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hG_H3 := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hall_ft := lem_p1_all_ft hF hlen hle hxK hyK hne hnonfull hmin
    have hT_other_ne : (maskElems T).filter (fun v => v != z0) ≠ [] := fun hem => by
      have hsub1 : ∀ v ∈ maskElems T, v ∈ ([z0] : List Nat) := fun v hv =>
        List.mem_singleton.mpr (Classical.byContradiction fun hne_vz =>
          have : v ∈ (maskElems T).filter (fun v => v != z0) := List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hne_vz⟩
          by rw [hem] at this; cases this)
      have := nodup_length_le_of_subset (maskElems_nodup T) hsub1
      have hcardT : (maskElems T).length = maskCard T := rfl
      simp at this; omega
    obtain ⟨zstar, hzs_mem, hzs_max⟩ := list_max_elem_nat ((maskElems T).filter (fun v => v != z0)) hT_other_ne (freq F)
    have hzs_flt := List.mem_filter.mp hzs_mem
    have hzsT : memBit zstar T = true := mem_maskElems.mp hzs_flt.1
    have hzne : z0 ≠ zstar := Ne.symm (by simpa using hzs_flt.2)
    have herr0 : errTCount F T z0 = 0 := by
      have hz0U : memBit z0 U = true := subsetMask_iff.mp hTU z0 hz0T
      have hfz0 : freq F z0 = t := ((memBit_critMask_iff F t z0).mp hz0K).2
      have hem : (maskElems T).filter (fun u => u != z0 && !memBit z0 (maxAvoid F u)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        by_cases huz : u = z0
        · simp [huz]
        · have hmem := crit_mem_maxAvoid hF hle hlen hz0U (subsetMask_iff.mp hTU u (mem_maskElems.mp hu)) hfz0 (Ne.symm huz)
          simp [hmem]
      unfold errTCount; rw [hem, List.length_nil]
    have herr_zs_le : Int.ofNat (errTCount F T zstar) ≤ Int.ofNat t - Int.ofNat (freq F zstar) := by
      by_cases hzsK : memBit zstar K = true
      · have hzsU : memBit zstar U = true := subsetMask_iff.mp hTU zstar hzsT
        have hfzs : freq F zstar = t := ((memBit_critMask_iff F t zstar).mp hzsK).2
        have hem : (maskElems T).filter (fun u => u != zstar && !memBit zstar (maxAvoid F u)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          by_cases huz : u = zstar
          · simp [huz]
          · have hmem := crit_mem_maxAvoid hF hle hlen hzsU (subsetMask_iff.mp hTU u (mem_maskElems.mp hu)) hfzs (Ne.symm huz)
            simp [hmem]
        unfold errTCount; rw [hem, List.length_nil]; simp only [Int.ofNat_eq_natCast]; omega
      · have hfzs_lt : freq F zstar < t := Classical.byContradiction fun hge =>
          hzsK ((memBit_critMask_iff F t zstar).mpr ⟨subsetMask_iff.mp hTU zstar hzsT, by have := hle zstar; omega⟩)
        have hsub_singleton : ∀ u ∈ (maskElems T).filter (fun u => u != zstar && !memBit zstar (maxAvoid F u)),
            u = z0 := fun u hu => by
          have hu' := List.mem_filter.mp hu
          have hne_uzs : u ≠ zstar := by simpa using ((Bool.and_eq_true _ _).mp hu'.2).1
          have hno_zs : memBit zstar (maxAvoid F u) = false := by
            simpa using ((Bool.and_eq_true _ _).mp hu'.2).2
          exact Classical.byContradiction fun hne_uz0 => by
            have hfu_le : freq F u ≤ freq F zstar := hzs_max u (List.mem_filter.mpr ⟨hu'.1, by simp [hne_uz0]⟩)
            have hsub_flt : ∀ A ∈ F.filter (fun A => !memBit u A),
                A ∈ F.filter (fun A => !memBit zstar A) := fun A hA => by
              have hA' := List.mem_filter.mp hA
              have hsubC := subset_maxAvoid hA'.1 (by simpa using hA'.2)
              have hzsA : memBit zstar A = false := by
                cases h : memBit zstar A with
                | false => rfl
                | true => have := subsetMask_iff.mp hsubC zstar h; rw [hno_zs] at this; cases this
              exact List.mem_filter.mpr ⟨hA'.1, by simp [hzsA]⟩
            have hlen_sub := nodup_length_le_of_subset (hF.1.1.1.filter _) hsub_flt
            have h1 := freq_add_not_freq F u
            have h2 := freq_add_not_freq F zstar
            have hf_eq : freq F u = freq F zstar := by unfold freq at h1 h2 hfu_le ⊢; omega
            have hlen_eq : (F.filter (fun A => !memBit u A)).length =
                (F.filter (fun A => !memBit zstar A)).length := by unfold freq at h1 h2 hf_eq; omega
            have heq_flt := eq_of_nodup_subset_length_eq (hF.1.1.1.filter _) (hF.1.1.1.filter _) hsub_flt hlen_eq
            obtain ⟨A, hAF, hne_bit⟩ := lem_separating hF (subsetMask_iff.mp hTU u (mem_maskElems.mp hu'.1))
              (subsetMask_iff.mp hTU zstar hzsT) hne_uzs
            cases huA : memBit u A with
            | false =>
              have hA2 := hsub_flt A (List.mem_filter.mpr ⟨hAF, by simp [huA]⟩)
              have hzsA : memBit zstar A = false := by simpa using (List.mem_filter.mp hA2).2
              rw [huA, hzsA] at hne_bit; exact hne_bit rfl
            | true =>
              cases hzsA : memBit zstar A with
              | true => rw [huA, hzsA] at hne_bit; exact hne_bit rfl
              | false =>
                have hA1 := heq_flt A (List.mem_filter.mpr ⟨hAF, by simp [hzsA]⟩)
                have huA' : memBit u A = false := by simpa using (List.mem_filter.mp hA1).2
                rw [huA'] at huA; cases huA
        have hle1 : errTCount F T zstar ≤ 1 := by
          unfold errTCount
          have hsub1 : ∀ u ∈ (maskElems T).filter (fun u => u != zstar && !memBit zstar (maxAvoid F u)),
              u ∈ ([z0] : List Nat) := fun u hu => List.mem_singleton.mpr (hsub_singleton u hu)
          have hle_c := nodup_length_le_of_subset ((maskElems_nodup T).filter _) hsub1
          simp at hle_c; exact hle_c
        simp only [Int.ofNat_eq_natCast]; omega
    have hh00_ub : ∀ p, memBit p P = true → memBit p K = true →
        h00Count F T P p z0 zstar ≤ maskCard T - 1 := fun p hpP hpK => by
      let H00 := (layerHMinus F T P p).filter (fun A => !memBit z0 A && !memBit zstar A)
      have hH00_nd : H00.Nodup := ((hH_nd p).filter _).filter _
      have hH00_uc : UnionClosed H00 := fun a ha b hb => by
        have ha' := List.mem_filter.mp ha
        have hb' := List.mem_filter.mp hb
        have ha0 : memBit z0 a = false := by simpa using ((Bool.and_eq_true _ _).mp ha'.2).1
        have has : memBit zstar a = false := by simpa using ((Bool.and_eq_true _ _).mp ha'.2).2
        have hb0 : memBit z0 b = false := by simpa using ((Bool.and_eq_true _ _).mp hb'.2).1
        have hbs : memBit zstar b = false := by simpa using ((Bool.and_eq_true _ _).mp hb'.2).2
        have hab0 : memBit z0 (a ||| b) = false := by rw [memBit_or, ha0, hb0]; rfl
        have habs : memBit zstar (a ||| b) = false := by rw [memBit_or, has, hbs]; rfl
        have hab_neT : (a ||| b) ≠ T := fun heq => by
          have h1 := congrArg (memBit z0) heq; rw [hab0, hz0T] at h1; cases h1
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hH_uc p a (List.mem_filter.mp ha'.1).1
          b (List.mem_filter.mp hb'.1).1, by simp [hab_neT]⟩, by simp [hab0, habs]⟩
      by_cases hem : H00 = []
      · change H00.length ≤ maskCard T - 1; rw [hem, List.length_nil]; omega
      · have hH00_H2 : HeightAtMost H00 2 := fun c hc hch => by
          cases hch with
          | nil => simp
          | singleton _ => simp
          | @cons S1 S2 rest h12 hrest =>
            cases hrest with
            | singleton => simp
            | @cons _ S3 _ h23 _ =>
              exfalso
              let Qp := sdiffMask P (1 <<< p)
              have hS1 := List.mem_filter.mp (hc S1 (by simp))
              have hS2 := List.mem_filter.mp (hc S2 (by simp))
              have hS3 := List.mem_filter.mp (hc S3 (by simp))
              have hS1_H := (hH_iff p hpP S1).mp (List.mem_filter.mp hS1.1).1
              have hS2_H := (hH_iff p hpP S2).mp (List.mem_filter.mp hS2.1).1
              have hS3_H := (hH_iff p hpP S3).mp (List.mem_filter.mp hS3.1).1
              have hlift : ∀ {A B : Nat}, subsetMask A T = true → subsetMask B T = true →
                  strictSubsetMask A B = true → strictSubsetMask (A ||| Qp) (B ||| Qp) = true :=
                fun {A B} hAT hBT hAB => by
                  rw [strictSubsetMask_iff] at hAB ⊢
                  refine ⟨fun heq => hAB.1 (mask_ext.mp fun w => ?_),
                    or_subsetMask_iff.mpr ⟨subsetMask_trans hAB.2 (subsetMask_or_left B Qp), subsetMask_or_right B Qp⟩⟩
                  by_cases hwT : memBit w T = true
                  · have h1 := congrArg (memBit w) heq
                    have hwQp : memBit w Qp = false := by
                      have hd := congrArg (memBit w) hTP_disj
                      rw [memBit_and, hwT, Bool.true_and, memBit_zero] at hd
                      dsimp only [Qp]; rw [memBit_sdiffMask, hd, Bool.false_and]
                    rw [memBit_or, memBit_or, hwQp, Bool.or_false, Bool.or_false] at h1; exact h1
                  · have hwTf : memBit w T = false := Bool.eq_false_iff.mpr hwT
                    have hA : memBit w A = false := Bool.eq_false_iff.mpr fun h => by
                      have := subsetMask_iff.mp hAT w h; rw [hwTf] at this; cases this
                    have hB : memBit w B = false := Bool.eq_false_iff.mpr fun h => by
                      have := subsetMask_iff.mp hBT w h; rw [hwTf] at this; cases this
                    rw [hA, hB]
              have hz0_S3 : memBit z0 S3 = false := by simpa using ((Bool.and_eq_true _ _).mp hS3.2).1
              have hzs_S3 : memBit zstar S3 = false := by simpa using ((Bool.and_eq_true _ _).mp hS3.2).2
              exact six_chain_contradiction hF hlen hle hxK hyK hne hnonfull hpP hpK hz0T hz0K hzsT hzne
                (hall_ft p z0 (by rw [memBit_and, hpP, hpK]; rfl) (by rw [memBit_and, hz0T, hz0K]; rfl))
                hS1_H.2 hS2_H.2 hS3_H.2
                (hlift hS1_H.1 hS2_H.1 h12) (hlift hS2_H.1 hS3_H.1 h23)
                (subset_avoid2_Qp hTU hTP_or hTP_disj hS3_H.1 hz0_S3 hzs_S3 hpP hz0T hzsT)
        have hlen_le := lem_h2_count hH00_nd hem hH00_uc hH00_H2
        have hM_sub : subsetMask (unionAll H00) (sdiffMask T ((1 <<< z0) ||| (1 <<< zstar))) = true := by
          rw [unionAll_subset_iff]; intro S hS
          have hS' := List.mem_filter.mp hS
          have hST := ((hH_iff p hpP S).mp (List.mem_filter.mp hS'.1).1).1
          have hz0S : memBit z0 S = false := by simpa using ((Bool.and_eq_true _ _).mp hS'.2).1
          have hzsS : memBit zstar S = false := by simpa using ((Bool.and_eq_true _ _).mp hS'.2).2
          rw [subsetMask_iff]; intro w hw
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, subsetMask_iff.mp hST w hw]
          have hne0 : w ≠ z0 := fun heq => by subst heq; rw [hz0S] at hw; cases hw
          have hnes : w ≠ zstar := fun heq => by subst heq; rw [hzsS] at hw; cases hw
          simp [hne0, hnes]
        have hcard_T2 : maskCard (sdiffMask T ((1 <<< z0) ||| (1 <<< zstar))) + 2 = maskCard T := by
          have hsub2 : subsetMask ((1 <<< z0) ||| (1 <<< zstar)) T = true := by
            rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
            exact ⟨fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hz0T,
                   fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hzsT⟩
          have hs := maskCard_sdiff hsub2
          have hd0 : ((1 <<< z0) &&& (1 <<< zstar)) = 0 := mask_ext.mp fun w => by
            rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
            by_cases hw : w = z0 <;> simp [hw, hzne]
          rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hs; exact hs
        have hle_M := maskCard_le_of_subset hM_sub
        change H00.length ≤ maskCard T - 1; omega
    let P_rem := (maskElems P).filter (fun p => p != x && p != y)
    have hlen_Prem : maskCard P = 2 + P_rem.length :=
      (filter_split2 (maskElems_nodup P) (mem_maskElems.mpr hxP) (mem_maskElems.mpr hyP) hne (fun _ => 0)).2
    have hP_rem_mem : ∀ p ∈ P_rem, memBit p P = true := fun p hp =>
      mem_maskElems.mp (List.mem_filter.mp hp).1
    have hfid0 := layer_freq_id hF hlen hle hxK hyK hne hnonfull hz0T
    have hfids := layer_freq_id hF hlen hle hxK hyK hne hnonfull hzsT
    change Int.ofNat ((maskElems P).map (fun p => apCount F T P p z0)).sum +
      Int.ofNat (bwCount F T P z0) + (Int.ofNat t - Int.ofNat (freq F z0)) =
      Int.ofNat (avoidG F T P z0).length + (Int.ofNat t - Int.ofNat (layerG F T P).length - Int.ofNat (maskCard U)) +
      Int.ofNat (errTCount F T z0) at hfid0
    change Int.ofNat ((maskElems P).map (fun p => apCount F T P p zstar)).sum +
      Int.ofNat (bwCount F T P zstar) + (Int.ofNat t - Int.ofNat (freq F zstar)) =
      Int.ofNat (avoidG F T P zstar).length + (Int.ofNat t - Int.ofNat (layerG F T P).length - Int.ofNat (maskCard U)) +
      Int.ofNat (errTCount F T zstar) at hfids
    have hsp_a0 := (filter_split2 (maskElems_nodup P) (mem_maskElems.mpr hxP) (mem_maskElems.mpr hyP) hne
      (fun p => apCount F T P p z0)).1
    have hsp_as := (filter_split2 (maskElems_nodup P) (mem_maskElems.mpr hxP) (mem_maskElems.mpr hyP) hne
      (fun p => apCount F T P p zstar)).1
    have hie_x := layerH_ie_id hF hlen hle hxK hyK hne hnonfull hxP hz0T hzsT hzne
    have hie_y := layerH_ie_id hF hlen hle hxK hyK hne hnonfull hyP hz0T hzsT hzne
    change Int.ofNat (apCount F T P x z0) + Int.ofNat (apCount F T P x zstar) -
      Int.ofNat (x11Count F T P x z0 zstar) + Int.ofNat (h00Count F T P x z0 zstar) =
      Int.ofNat t - Int.ofNat (layerG F T P).length - 1 + (Int.ofNat t - Int.ofNat (freq F x)) at hie_x
    change Int.ofNat (apCount F T P y z0) + Int.ofNat (apCount F T P y zstar) -
      Int.ofNat (x11Count F T P y z0 zstar) + Int.ofNat (h00Count F T P y z0 zstar) =
      Int.ofNat t - Int.ofNat (layerG F T P).length - 1 + (Int.ofNat t - Int.ofNat (freq F y)) at hie_y
    have hfx_t : freq F x = t := ((memBit_critMask_iff F t x).mp hxK).2
    have hfy_t : freq F y = t := ((memBit_critMask_iff F t y).mp hyK).2
    have hie_rem : Int.ofNat (P_rem.map (fun p => apCount F T P p z0)).sum +
        Int.ofNat (P_rem.map (fun p => apCount F T P p zstar)).sum -
        Int.ofNat (P_rem.map (fun p => x11Count F T P p z0 zstar)).sum +
        Int.ofNat (P_rem.map (fun p => h00Count F T P p z0 zstar)).sum -
        ((Int.ofNat (maskCard P) - 2) * (Int.ofNat t - Int.ofNat (layerG F T P).length - 1) +
          (P_rem.map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum) = 0 := by
      have h1 : (P_rem.map (fun p => Int.ofNat (apCount F T P p z0) + Int.ofNat (apCount F T P p zstar) -
          Int.ofNat (x11Count F T P p z0 zstar) + Int.ofNat (h00Count F T P p z0 zstar))).sum =
          (P_rem.map (fun p => (Int.ofNat t - Int.ofNat (layerG F T P).length - 1) +
            (Int.ofNat t - Int.ofNat (freq F p)))).sum := by
        apply congrArg List.sum; apply List.map_congr_left
        intro p hp
        have hi := layerH_ie_id hF hlen hle hxK hyK hne hnonfull (hP_rem_mem p hp) hz0T hzsT hzne
        dsimp only at hi; exact hi
      have hL : (P_rem.map (fun p => Int.ofNat (apCount F T P p z0) + Int.ofNat (apCount F T P p zstar) -
          Int.ofNat (x11Count F T P p z0 zstar) + Int.ofNat (h00Count F T P p z0 zstar))).sum =
          Int.ofNat (P_rem.map (fun p => apCount F T P p z0)).sum +
          Int.ofNat (P_rem.map (fun p => apCount F T P p zstar)).sum -
          Int.ofNat (P_rem.map (fun p => x11Count F T P p z0 zstar)).sum +
          Int.ofNat (P_rem.map (fun p => h00Count F T P p z0 zstar)).sum := by
        induction P_rem with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Int.ofNat_eq_natCast] at *; omega
      have hR : (P_rem.map (fun p => (Int.ofNat t - Int.ofNat (layerG F T P).length - 1) +
          (Int.ofNat t - Int.ofNat (freq F p)))).sum =
          (Int.ofNat (maskCard P) - 2) * (Int.ofNat t - Int.ofNat (layerG F T P).length - 1) +
          (P_rem.map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum := by
        rw [list_sum_map_add, list_sum_map_const]
        have : (P_rem.length : Int) = Int.ofNat (maskCard P) - 2 := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [this]
      rw [hL, hR] at h1; exact Int.sub_eq_zero.mpr h1
    have hsd_rem_nonneg : (P_rem.map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum ≥ 0 := by
      have h0 := list_sum_map_const P_rem (0 : Int)
      have hle_sum := list_sum_map_le P_rem (fun _ => (0 : Int))
        (fun p => Int.ofNat t - Int.ofNat (freq F p))
        (fun p _ => by have := hle p; simp only [Int.ofNat_eq_natCast]; omega)
      rw [h0] at hle_sum; omega
    have h_x11_symm : ∀ p, x11Count F T P p zstar z0 = x11Count F T P p z0 zstar := fun p =>
      congrArg List.length (List.filter_congr fun A _ => Bool.and_comm _ _)
    have h_h00_symm : ∀ p, h00Count F T P p zstar z0 = h00Count F T P p z0 zstar := fun p =>
      congrArg List.length (List.filter_congr fun A _ => Bool.and_comm _ _)
    have hM_card_le : ∀ {z : Nat}, memBit z T = true →
        maskCard (unionAll (avoidG F T P z)) + 1 ≤ maskCard T := fun {z} hzT => by
      have hsub : subsetMask (unionAll (avoidG F T P z)) (sdiffMask T (1 <<< z)) = true := by
        rw [unionAll_subset_iff]; intro A hA
        have hA' := List.mem_filter.mp hA
        have hzA : memBit z A = false := by simpa using hA'.2
        rw [subsetMask_iff]; intro w hw
        rw [memBit_sdiffMask, memBit_one_shiftLeft, subsetMask_iff.mp ((hG_iff A).mp hA'.1).1 w hw]
        have hne_w : w ≠ z := fun heq => by subst heq; rw [hzA] at hw; cases hw
        simp [hne_w]
      have hsubz : subsetMask (1 <<< z) T = true := subsetMask_iff.mpr fun w hw => by
        rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hzT
      have hs := maskCard_sdiff hsubz; rw [maskCard_one_shiftLeft] at hs
      have hle_M := maskCard_le_of_subset hsub; omega
    let b12 := memBit z0 (unionAll (avoidG F T P zstar))
    let b21 := memBit zstar (unionAll (avoidG F T P z0))
    have hb21_p : b21 = true → ∀ p, memBit p P = true →
        Int.ofNat (apCount F T P p zstar) - Int.ofNat (x11Count F T P p z0 zstar) +
          Int.ofNat (maskCard T) - Int.ofNat (avoidG F T P z0).length -
          Int.ofNat (h00Count F T P p z0 zstar) ≥ 0 := fun hb p hpP => by
      have hcol := lem_p1_n34a_collision_ub hF hlen hle hxK hyK hne hnonfull hpP hz0T hzsT hzne hb
      change Int.ofNat (h00Count F T P p z0 zstar) ≤ Int.ofNat (apCount F T P p zstar) -
        Int.ofNat (x11Count F T P p z0 zstar) + (Int.ofNat (maskCard (unionAll (avoidG F T P z0))) -
        Int.ofNat (avoidG F T P z0).length + 1) at hcol
      have hMc := hM_card_le hz0T; simp only [Int.ofNat_eq_natCast] at hcol ⊢; omega
    have hb12_p : b12 = true → ∀ p, memBit p P = true →
        Int.ofNat (apCount F T P p z0) - Int.ofNat (x11Count F T P p z0 zstar) +
          Int.ofNat (maskCard T) - Int.ofNat (avoidG F T P zstar).length -
          Int.ofNat (h00Count F T P p z0 zstar) ≥ 0 := fun hb p hpP => by
      have hcol := lem_p1_n34a_collision_ub hF hlen hle hxK hyK hne hnonfull hpP hzsT hz0T (Ne.symm hzne) hb
      change Int.ofNat (h00Count F T P p zstar z0) ≤ Int.ofNat (apCount F T P p z0) -
        Int.ofNat (x11Count F T P p zstar z0) + (Int.ofNat (maskCard (unionAll (avoidG F T P zstar))) -
        Int.ofNat (avoidG F T P zstar).length + 1) at hcol
      rw [h_x11_symm p, h_h00_symm p] at hcol
      have hMc := hM_card_le hzsT; simp only [Int.ofNat_eq_natCast] at hcol ⊢; omega
    have heq_mode_pf : b12 = false → b21 = false →
        Int.ofNat (avoidG F T P z0).length - Int.ofNat (avoidG F T P zstar).length = 0 ∧
        Int.ofNat (maskCard T) - 1 - Int.ofNat (avoidG F T P z0).length ≥ 0 := fun hb12f hb21f => by
      have hsub_0s : (avoidG F T P z0).length ≤ (avoidG F T P zstar).length :=
        nodup_length_le_of_subset (avoidG_nodup hG_nd) fun A hA => by
          have hA' := List.mem_filter.mp hA
          have hzsA : memBit zstar A = false := Bool.eq_false_iff.mpr fun h => by
            have h1 : memBit zstar (unionAll (avoidG F T P z0)) = true := by
              rw [memBit_unionAll, List.any_eq_true]; exact ⟨A, hA, h⟩
            change b21 = true at h1; rw [hb21f] at h1; cases h1
          exact List.mem_filter.mpr ⟨hA'.1, by simp [hzsA]⟩
      have hsub_s0 : (avoidG F T P zstar).length ≤ (avoidG F T P z0).length :=
        nodup_length_le_of_subset (avoidG_nodup hG_nd) fun A hA => by
          have hA' := List.mem_filter.mp hA
          have hz0A : memBit z0 A = false := Bool.eq_false_iff.mpr fun h => by
            have h1 : memBit z0 (unionAll (avoidG F T P zstar)) = true := by
              rw [memBit_unionAll, List.any_eq_true]; exact ⟨A, hA, h⟩
            change b12 = true at h1; rw [hb12f] at h1; cases h1
          exact List.mem_filter.mpr ⟨hA'.1, by simp [hz0A]⟩
      have hM0_sub2 : subsetMask (unionAll (avoidG F T P z0)) (sdiffMask T ((1 <<< z0) ||| (1 <<< zstar))) = true := by
        rw [unionAll_subset_iff]; intro A hA
        have hA' := List.mem_filter.mp hA
        have hAT := ((hG_iff A).mp hA'.1).1
        have hz0A : memBit z0 A = false := by simpa using hA'.2
        have hzsA : memBit zstar A = false := Bool.eq_false_iff.mpr fun h => by
          have h1 : memBit zstar (unionAll (avoidG F T P z0)) = true := by
            rw [memBit_unionAll, List.any_eq_true]; exact ⟨A, hA, h⟩
          change b21 = true at h1; rw [hb21f] at h1; cases h1
        rw [subsetMask_iff]; intro w hw
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, subsetMask_iff.mp hAT w hw]
        have h1 : w ≠ z0 := fun heq => by subst heq; rw [hz0A] at hw; cases hw
        have h2 : w ≠ zstar := fun heq => by subst heq; rw [hzsA] at hw; cases hw
        simp [h1, h2]
      have hcard_T2 : maskCard (sdiffMask T ((1 <<< z0) ||| (1 <<< zstar))) + 2 = maskCard T := by
        have hsub2 : subsetMask ((1 <<< z0) ||| (1 <<< zstar)) T = true := by
          rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
          exact ⟨fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hz0T,
                 fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hzsT⟩
        have hs := maskCard_sdiff hsub2
        have hd0 : ((1 <<< z0) &&& (1 <<< zstar)) = 0 := mask_ext.mp fun w => by
          rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
          by_cases hw : w = z0 <;> simp [hw, hzne]
        rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hs; exact hs
      have hlen_M0 := (avoidG_len_le hG_nd hG_uc hT_G hG_H3 hG_iff hz0T).2.2
      have hle_M0 := maskCard_le_of_subset hM0_sub2
      simp only [Int.ofNat_eq_natCast]; omega
    have heq_h00_s0_pf : b12 = false → b21 = false → Int.ofNat (avoidG F T P z0).length ≥ 2 →
        Int.ofNat (h00Count F T P x z0 zstar) = 0 ∧ Int.ofNat (h00Count F T P y z0 zstar) = 0 :=
      fun _ hb21f hs0_ge2 => by
        have hs0_2 : (avoidG F T P z0).length ≥ 2 := by simp only [Int.ofNat_eq_natCast] at hs0_ge2; omega
        have hne0 : avoidG F T P z0 ≠ [] := fun hem => by rw [hem, List.length_nil] at hs0_2; omega
        let M0 := unionAll (avoidG F T P z0)
        have hM0_mem : M0 ∈ avoidG F T P z0 := unionAll_mem hne0 (avoidG_unionClosed hG_uc)
        have hM0_G := (List.mem_filter.mp hM0_mem).1
        have hM0_F := ((hG_iff M0).mp hM0_G).2
        have hM0_T := ((hG_iff M0).mp hM0_G).1
        have hne_flt0 : (avoidG F T P z0).filter (fun A => A != M0) ≠ [] := fun hem => by
          have hsub1 : ∀ A ∈ avoidG F T P z0, A ∈ ([M0] : List Nat) := fun A hA =>
            List.mem_singleton.mpr (Classical.byContradiction fun hneA =>
              have : A ∈ (avoidG F T P z0).filter (fun A => A != M0) := List.mem_filter.mpr ⟨hA, bne_iff_ne.mpr hneA⟩
              by rw [hem] at this; cases this)
          have := nodup_length_le_of_subset (avoidG_nodup hG_nd) hsub1; simp at this; omega
        obtain ⟨A0, hA0⟩ := List.exists_mem_of_ne_nil (l := (avoidG F T P z0).filter (fun A => A != M0)) hne_flt0
        have hA0_mem := (List.mem_filter.mp hA0).1
        have hA0_F := ((hG_iff A0).mp (List.mem_filter.mp hA0_mem).1).2
        have hA0_M0 : strictSubsetMask A0 M0 = true :=
          strictSubsetMask_iff.mpr ⟨by simpa using (List.mem_filter.mp hA0).2, subset_unionAll hA0_mem⟩
        have h_eq0 : ∀ p, memBit p P = true → memBit p K = true → h00Count F T P p z0 zstar = 0 := fun p hpP hpK =>
          Classical.byContradiction fun hne0_cnt => by
            let H00 := (layerHMinus F T P p).filter (fun A => !memBit z0 A && !memBit zstar A)
            have hneH : H00 ≠ [] := fun hem => hne0_cnt (by change H00.length = 0; rw [hem]; rfl)
            obtain ⟨B, hB_mem⟩ := List.exists_mem_of_ne_nil (l := H00) hneH
            have hB' := List.mem_filter.mp hB_mem
            have hBH := (hH_iff p hpP B).mp (List.mem_filter.mp hB'.1).1
            let Qp := sdiffMask P (1 <<< p)
            have hQp_ne0 : Qp ≠ 0 := fun heq => by
              have hsubp : subsetMask (1 <<< p) P = true := subsetMask_iff.mpr fun w hw => by
                rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hpP
              have hs := maskCard_sdiff hsubp
              rw [show sdiffMask P (1 <<< p) = Qp from rfl, heq, maskCard_zero, maskCard_one_shiftLeft] at hs; omega
            obtain ⟨q, hqQp⟩ : ∃ q, memBit q Qp = true := Classical.byContradiction fun hno =>
              hQp_ne0 (mask_ext.mp fun w => by rw [memBit_zero]; exact Bool.eq_false_iff.mpr fun h => hno ⟨w, h⟩)
            have hqM0 : memBit q M0 = false := by
              have hqP : memBit q P = true := by
                dsimp only [Qp] at hqQp; rw [memBit_sdiffMask] at hqQp; exact ((Bool.and_eq_true _ _).mp hqQp).1
              have hd := congrArg (memBit q) hTP_disj
              rw [memBit_and, hqP, Bool.and_true, memBit_zero] at hd
              cases h : memBit q M0 with
              | false => rfl
              | true => have := subsetMask_iff.mp hM0_T q h; rw [this] at hd; cases hd
            have hM0_up : strictSubsetMask M0 (M0 ||| (B ||| Qp)) = true :=
              strictSubsetMask_iff.mpr ⟨(fun heq => by
                have h1 := congrArg (memBit q) heq; rw [hqM0, memBit_or, memBit_or, hqQp, Bool.or_true, Bool.or_true] at h1; cases h1),
                subsetMask_or_left M0 (B ||| Qp)⟩
            have hz0_M0 : memBit z0 M0 = false := by simpa using (List.mem_filter.mp hM0_mem).2
            have hzs_M0 : memBit zstar M0 = false := Bool.eq_false_iff.mpr fun h => by
              change b21 = true at h; rw [hb21f] at h; cases h
            have hz0_B : memBit z0 B = false := by simpa using ((Bool.and_eq_true _ _).mp hB'.2).1
            have hzs_B : memBit zstar B = false := by simpa using ((Bool.and_eq_true _ _).mp hB'.2).2
            have hMB_sub : subsetMask (M0 ||| B) T = true := or_subsetMask_iff.mpr ⟨hM0_T, hBH.1⟩
            have hz0_MB : memBit z0 (M0 ||| B) = false := by rw [memBit_or, hz0_M0, hz0_B]; rfl
            have hzs_MB : memBit zstar (M0 ||| B) = false := by rw [memBit_or, hzs_M0, hzs_B]; rfl
            have hsub3 := subset_avoid2_Qp hTU hTP_or hTP_disj hMB_sub hz0_MB hzs_MB hpP hz0T hzsT
            have hassoc : (M0 ||| (B ||| Qp)) = ((M0 ||| B) ||| Qp) := mask_ext.mp fun w => by
              simp only [memBit_or, Bool.or_assoc]
            rw [← hassoc] at hsub3
            exact six_chain_contradiction hF hlen hle hxK hyK hne hnonfull hpP hpK hz0T hz0K hzsT hzne
              (hall_ft p z0 (by rw [memBit_and, hpP, hpK]; rfl) (by rw [memBit_and, hz0T, hz0K]; rfl))
              hA0_F hM0_F (hF.1.1.2.2.2 M0 hM0_F (B ||| Qp) hBH.2) hA0_M0 hM0_up hsub3
        rw [h_eq0 x hxP hxK, h_eq0 y hyP hyK]; exact ⟨rfl, rfl⟩
    have hb21_not1_pf : b21 = true → b12 = false → 1 - Int.ofNat (avoidG F T P zstar).length ≥ 0 :=
      fun hb21t hb12f => by
        have hle1 := avoidG_s_le_1 hG_nd hG_uc hT_G hG_H3 hG_iff hzsT hz0T hb12f hb21t
        simp only [Int.ofNat_eq_natCast]; omega
    have hb12_not1_pf : b12 = true → b21 = false → 1 - Int.ofNat (avoidG F T P z0).length ≥ 0 :=
      fun hb12t hb21f => by
        have hle1 := avoidG_s_le_1 hG_nd hG_uc hT_G hG_H3 hG_iff hz0T hzsT hb21f hb12t
        simp only [Int.ofNat_eq_natCast]; omega
    exact prop_s_m1_contradiction
      { k := Int.ofNat (maskCard P)
        r := Int.ofNat (maskCard T)
        n := Int.ofNat (maskCard U)
        t := Int.ofNat t
        g := Int.ofNat (layerG F T P).length
        s0 := Int.ofNat (avoidG F T P z0).length
        ss := Int.ofNat (avoidG F T P zstar).length
        bw0 := Int.ofNat (bwCount F T P z0)
        bws := Int.ofNat (bwCount F T P zstar)
        ds := Int.ofNat t - Int.ofNat (freq F zstar) - Int.ofNat (errTCount F T zstar)
        sd_rem := (P_rem.map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum
        a0_0 := Int.ofNat (apCount F T P x z0)
        a0_1 := Int.ofNat (apCount F T P y z0)
        a0_rem := Int.ofNat (P_rem.map (fun p => apCount F T P p z0)).sum
        as_0 := Int.ofNat (apCount F T P x zstar)
        as_1 := Int.ofNat (apCount F T P y zstar)
        as_rem := Int.ofNat (P_rem.map (fun p => apCount F T P p zstar)).sum
        x11_0 := Int.ofNat (x11Count F T P x z0 zstar)
        x11_1 := Int.ofNat (x11Count F T P y z0 zstar)
        x11_rem := Int.ofNat (P_rem.map (fun p => x11Count F T P p z0 zstar)).sum
        h00_0 := Int.ofNat (h00Count F T P x z0 zstar)
        h00_1 := Int.ofNat (h00Count F T P y z0 zstar)
        h00_rem := Int.ofNat (P_rem.map (fun p => h00Count F T P p z0 zstar)).sum
        b12 := b12
        b21 := b21
        hk := by simp only [Int.ofNat_eq_natCast]; omega
        hr := by simp only [Int.ofNat_eq_natCast]; omega
        htg := by simp only [Int.ofNat_eq_natCast]; omega
        hbw0 := by simp only [Int.ofNat_eq_natCast]; omega
        hbws := by simp only [Int.ofNat_eq_natCast]; omega
        hds := by simp only [Int.ofNat_eq_natCast] at herr_zs_le ⊢; omega
        hsd_rem := hsd_rem_nonneg
        ha0_0 := by simp only [Int.ofNat_eq_natCast]; omega
        ha0_1 := by simp only [Int.ofNat_eq_natCast]; omega
        ha0_rem := by simp only [Int.ofNat_eq_natCast]; omega
        has_0 := by simp only [Int.ofNat_eq_natCast]; omega
        has_1 := by simp only [Int.ofNat_eq_natCast]; omega
        has_rem := by simp only [Int.ofNat_eq_natCast]; omega
        hx11_0 := by simp only [Int.ofNat_eq_natCast]; omega
        hx11_1 := by simp only [Int.ofNat_eq_natCast]; omega
        hx11_rem := by simp only [Int.ofNat_eq_natCast]; omega
        hh00_0 := by simp only [Int.ofNat_eq_natCast]; omega
        hh00_1 := by simp only [Int.ofNat_eq_natCast]; omega
        hh00_rem := by simp only [Int.ofNat_eq_natCast]; omega
        hs0 := by simp only [Int.ofNat_eq_natCast]; omega
        hss := by simp only [Int.ofNat_eq_natCast]; omega
        heq_n := by simp only [Int.ofNat_eq_natCast]; omega
        heq_id0 := by
          have hfz0_t : freq F z0 = t := ((memBit_critMask_iff F t z0).mp hz0K).2
          rw [herr0, hsp_a0, hfz0_t] at hfid0
          dsimp only [P_rem] at hfid0 ⊢
          simp only [Int.ofNat_eq_natCast] at hfid0 ⊢; omega
        heq_ids := by
          rw [hsp_as] at hfids
          dsimp only [P_rem] at hfids ⊢
          simp only [Int.ofNat_eq_natCast] at hfids ⊢; omega
        heq_h0 := by rw [hfx_t] at hie_x; simp only [Int.ofNat_eq_natCast] at hie_x ⊢; omega
        heq_h1 := by rw [hfy_t] at hie_y; simp only [Int.ofNat_eq_natCast] at hie_y ⊢; omega
        heq_hrem := hie_rem
        hin_h0_ub := by have := hh00_ub x hxP hxK; simp only [Int.ofNat_eq_natCast]; omega
        hin_h1_ub := by have := hh00_ub y hyP hyK; simp only [Int.ofNat_eq_natCast]; omega
        hb21_0 := fun hb => by have := hb21_p hb x hxP; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        hb21_1 := fun hb => by have := hb21_p hb y hyP; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        hb21_r := fun hb => sum_collision_rem P_rem P hP_rem_mem hlen_Prem _ _ _ _ _ (hb21_p hb)
        hb12_0 := fun hb => by have := hb12_p hb x hxP; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        hb12_1 := fun hb => by have := hb12_p hb y hyP; simp only [Int.ofNat_eq_natCast] at this ⊢; omega
        hb12_r := fun hb => sum_collision_rem P_rem P hP_rem_mem hlen_Prem _ _ _ _ _ (hb12_p hb)
        heq_h00_s0 := heq_h00_s0_pf
        hb21_not1 := hb21_not1_pf
        hb12_not1 := hb12_not1_pf
        heq_mode := heq_mode_pf }
  have hk4 := lem_p1_n21c_k_ge_4 hF hlen hle hxK hyK hne hnonfull
  change maskCard K ≥ 4 at hk4
  have hKP : subsetMask K P = true := subsetMask_iff.mpr fun u huK => by
    have huU := ((memBit_critMask_iff F t u).mp huK).1
    have huT : memBit u T = false := by
      have h1 := congrArg (memBit u) hTK0
      rw [memBit_and, huK, Bool.and_true, memBit_zero] at h1; exact h1
    dsimp only [P]; rw [memBit_sdiffMask, huU, huT]; rfl
  have hle_KP := maskCard_le_of_subset hKP
  dsimp only [U, T, P, K] at hk4 hle_KP
  exact ⟨hTK0, by omega⟩

end FranklHeight5
