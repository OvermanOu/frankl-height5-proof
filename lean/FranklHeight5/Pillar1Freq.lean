import FranklHeight5.Pillar1Bridge

/-!
# Pillar 1 Frequency & Collision Bounds (§3.0 Identities and Lemma 1.2b / N34a)

Defines layer avoidance and intersection counts (`avoidG`, `layerHMinus`, `apCount`,
`errTCount`, `bwCount`, `x11Count`, `h00Count`) and proves:
- `avoidG_nodup`, `avoidG_unionClosed`, `avoidG_H2`, `avoidG_len_le`
- `layer_freq_id`
- `layerH_ie_id`
- `lem_p1_n34a_collision_ub`
-/

namespace FranklHeight5

/-! ## §3.0 Layer & Avoidance Counts -/

def avoidG (F : Family) (T P : Nat) (z : Nat) : Family :=
  (layerG F T P).filter (fun A => !memBit z A)

def layerHMinus (F : Family) (T P p : Nat) : Family :=
  (layerH F T P p).filter (fun A => A != T)

def apCount (F : Family) (T P p z : Nat) : Nat :=
  ((layerHMinus F T P p).filter (fun A => memBit z A)).length

def errTCount (F : Family) (T z : Nat) : Nat :=
  ((maskElems T).filter (fun u => u != z && !memBit z (maxAvoid F u))).length

def bwCount (F : Family) (T P z : Nat) : Nat :=
  ((layerW F T P).filter (fun A =>
    (A != T) && !((maskElems T).any (fun u => A == (maxAvoid F u &&& T))) && memBit z A)).length

def x11Count (F : Family) (T P p z1 z2 : Nat) : Nat :=
  ((layerHMinus F T P p).filter (fun A => memBit z1 A && memBit z2 A)).length

def h00Count (F : Family) (T P p z1 z2 : Nat) : Nat :=
  ((layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A)).length

theorem avoidG_nodup {F : Family} {T P z : Nat} (hnd : (layerG F T P).Nodup) :
    (avoidG F T P z).Nodup :=
  hnd.filter _

theorem avoidG_unionClosed {F : Family} {T P z : Nat} (huc : UnionClosed (layerG F T P)) :
    UnionClosed (avoidG F T P z) := by
  intro a ha b hb
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  refine List.mem_filter.mpr ⟨huc a ha'.1 b hb'.1, ?_⟩
  rw [memBit_or]
  have ha0 : memBit z a = false := by simpa using ha'.2
  have hb0 : memBit z b = false := by simpa using hb'.2
  simp [ha0, hb0]

theorem avoidG_H2 {F : Family} {T P z : Nat}
    (hT_G : T ∈ layerG F T P) (hG_H3 : HeightAtMost (layerG F T P) 3)
    (hG_iff : ∀ S, S ∈ layerG F T P ↔ subsetMask S T = true ∧ S ∈ F)
    (hzT : memBit z T = true) :
    HeightAtMost (avoidG F T P z) 2 := by
  intro c hc hch
  cases hch with
  | nil => simp
  | singleton _ => simp
  | @cons a b rest hab hrest =>
    cases hrest with
    | singleton => simp
    | @cons b' c' rest' hbc _ =>
      exfalso
      have haG : a ∈ layerG F T P := (List.mem_filter.mp (hc a (by simp))).1
      have hbG : b ∈ layerG F T P := (List.mem_filter.mp (hc b (by simp))).1
      have hc' := List.mem_filter.mp (hc c' (by simp))
      have hcG : c' ∈ layerG F T P := hc'.1
      have hcz : memBit z c' = false := by simpa using hc'.2
      have hcT_sub : subsetMask c' T = true := ((hG_iff c').mp hcG).1
      have hcT_ne : c' ≠ T := fun heq => by rw [heq, hzT] at hcz; cases hcz
      have hcT : strictSubsetMask c' T = true := strictSubsetMask_iff.mpr ⟨hcT_ne, hcT_sub⟩
      have h4 : StrictChain [a, b, c', T] :=
        StrictChain.cons hab (StrictChain.cons hbc (StrictChain.cons hcT (StrictChain.singleton T)))
      have hmem4 : ∀ x ∈ ([a, b, c', T] : List Nat), x ∈ layerG F T P := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | h4
        · exact haG
        · exact hbG
        · exact hcG
        · simp at h4; subst h4; exact hT_G
      have hle3 := hG_H3 [a, b, c', T] hmem4 h4
      simp at hle3

theorem avoidG_len_le {F : Family} {T P z : Nat}
    (hnd : (layerG F T P).Nodup) (huc : UnionClosed (layerG F T P))
    (hT_G : T ∈ layerG F T P) (hG_H3 : HeightAtMost (layerG F T P) 3)
    (hG_iff : ∀ S, S ∈ layerG F T P ↔ subsetMask S T = true ∧ S ∈ F)
    (hzT : memBit z T = true) :
    (avoidG F T P z).length ≤ maskCard (sdiffMask T (1 <<< z)) + 1 ∧
    (avoidG F T P z).length ≤ maskCard T ∧
    (avoidG F T P z).length ≤ maskCard (unionAll (avoidG F T P z)) + 1 := by
  have hz_sub : subsetMask (1 <<< z) T = true := by
    rw [subsetMask_iff]; intro w hw; rw [memBit_one_shiftLeft] at hw
    have : w = z := by simpa using hw
    subst this; exact hzT
  have hcard_Tz : maskCard (sdiffMask T (1 <<< z)) + 1 = maskCard T := by
    have hs := maskCard_sdiff hz_sub
    rw [maskCard_one_shiftLeft] at hs; exact hs
  have hM_sub : subsetMask (unionAll (avoidG F T P z)) (sdiffMask T (1 <<< z)) = true := by
    rw [unionAll_subset_iff]
    intro A hA
    have hA' := List.mem_filter.mp hA
    have hAT : subsetMask A T = true := ((hG_iff A).mp hA'.1).1
    have hAz : memBit z A = false := by simpa using hA'.2
    rw [subsetMask_iff]; intro w hw
    rw [memBit_sdiffMask, memBit_one_shiftLeft, subsetMask_iff.mp hAT w hw]
    have hne : w ≠ z := fun heq => by subst heq; rw [hAz] at hw; cases hw
    simp [beq_false_of_ne hne]
  have hM_le : maskCard (unionAll (avoidG F T P z)) ≤ maskCard (sdiffMask T (1 <<< z)) :=
    maskCard_le_of_subset hM_sub
  have hcount : (avoidG F T P z).length ≤ maskCard (unionAll (avoidG F T P z)) + 1 := by
    by_cases hem : avoidG F T P z = []
    · rw [hem]; simp
    · exact lem_h2_count (avoidG_nodup hnd) hem (avoidG_unionClosed huc)
        (avoidG_H2 hT_G hG_H3 hG_iff hzT)
  omega

/-! ## Local Helpers -/

private theorem nodup_filter_singleton_len {L : List Nat} (hnd : L.Nodup) {x : Nat}
    (hx : x ∈ L) (p : Nat → Bool) (hp : ∀ y ∈ L, p y = true → y = x) (hpx : p x = true) :
    (L.filter p).length = 1 := by
  have hiff : ∀ y, y ∈ L.filter p ↔ y ∈ ([x] : List Nat) := by
    intro y
    simp only [List.mem_filter, List.mem_cons]
    constructor
    · rintro ⟨hyL, hyp⟩; exact Or.inl (hp y hyL hyp)
    · rintro (rfl | hy)
      · exact ⟨hx, hpx⟩
      · cases hy
  have hnd1 : ([x] : List Nat).Nodup := by simp
  simpa using nodup_length_eq_of_iff (hnd.filter p) hnd1 hiff

private theorem mask_eq_of_and_TP {T P U A1 A2 : Nat} (hTP_or : (T ||| P) = U)
    (hU1 : subsetMask A1 U = true) (hU2 : subsetMask A2 U = true)
    (hT : (A1 &&& T) = (A2 &&& T)) (hP : (A1 &&& P) = (A2 &&& P)) : A1 = A2 := by
  apply mask_ext.mp; intro w
  by_cases hwT : memBit w T = true
  · have h := congrArg (memBit w) hT; rw [memBit_and, memBit_and, hwT, Bool.and_true, Bool.and_true] at h; exact h
  · have hwTf : memBit w T = false := Bool.eq_false_iff.mpr hwT
    by_cases hwP : memBit w P = true
    · have h := congrArg (memBit w) hP; rw [memBit_and, memBit_and, hwP, Bool.and_true, Bool.and_true] at h; exact h
    · have hwPf : memBit w P = false := Bool.eq_false_iff.mpr hwP
      have hwUf : memBit w U = false := by
        have h := congrArg (memBit w) hTP_or; rw [memBit_or, hwTf, hwPf] at h; exact h.symm
      have hw1 : memBit w A1 = false := Bool.eq_false_iff.mpr fun h => by
        have := subsetMask_iff.mp hU1 w h; rw [hwUf] at this; cases this
      have hw2 : memBit w A2 = false := Bool.eq_false_iff.mpr fun h => by
        have := subsetMask_iff.mp hU2 w h; rw [hwUf] at this; cases this
      rw [hw1, hw2]

private theorem mask_or_of_and_TP {T P U A Q : Nat} (hTP_or : (T ||| P) = U)
    (hAU : subsetMask A U = true) (hAP : (A &&& P) = Q) : ((A &&& T) ||| Q) = A := by
  apply mask_ext.mp; intro w
  rw [memBit_or, memBit_and, ← hAP, memBit_and]
  by_cases hwP : memBit w P = true
  · cases memBit w A <;> simp [hwP]
  · have hwPf : memBit w P = false := Bool.eq_false_iff.mpr hwP
    by_cases hwT : memBit w T = true
    · simp [hwT, hwPf]
    · have hwTf : memBit w T = false := Bool.eq_false_iff.mpr hwT
      have hwUf : memBit w U = false := by
        have h := congrArg (memBit w) hTP_or; rw [memBit_or, hwTf, hwPf] at h; exact h.symm
      have hwAf : memBit w A = false := Bool.eq_false_iff.mpr fun h => by
        have := subsetMask_iff.mp hAU w h; rw [hwUf] at this; cases this
      simp [hwAf]

private theorem exists_memBit_of_ne_zero {d : Nat} (hne : d ≠ 0) :
    ∃ u : Nat, memBit u d = true :=
  Classical.byContradiction fun hno => hne <| mask_ext.mp fun u => by
    rw [memBit_zero]
    exact Bool.eq_false_iff.mpr fun hu => hno ⟨u, hu⟩

private theorem sum_trace_filter_eq (P : Nat) :
    ∀ (Q L : List Nat), Q.Nodup → (∀ p ∈ Q, memBit p P = true) →
    (∀ A ∈ L, ∃ p ∈ Q, (A &&& P) = sdiffMask P (1 <<< p)) →
    L.length = (Q.map (fun p => (L.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length)).sum := by
  intro Q
  induction Q with
  | nil =>
    intro L _ _ hL
    cases L with
    | nil => simp
    | cons a _ => obtain ⟨_, hp, _⟩ := hL a (by simp); cases hp
  | cons p Q' ih =>
    intro L hnd hQP hL
    have hnd' := List.nodup_cons.mp hnd
    have hpP : memBit p P = true := hQP p (by simp)
    let pred : Nat → Bool := fun A => (A &&& P) == sdiffMask P (1 <<< p)
    have hsp := length_filter_add_not L pred
    let Lrest := L.filter (fun A => !pred A)
    have hLrest : ∀ A ∈ Lrest, ∃ q ∈ Q', (A &&& P) = sdiffMask P (1 <<< q) := by
      intro A hA
      have hA' := List.mem_filter.mp hA
      obtain ⟨q, hqQ, hqeq⟩ := hL A hA'.1
      rcases List.mem_cons.mp hqQ with rfl | hq'
      · exfalso
        have hpred : pred A = true := by dsimp only [pred]; simp [hqeq]
        rw [hpred] at hA'; simp at hA'
      · exact ⟨q, hq', hqeq⟩
    have ih_rest := ih Lrest hnd'.2 (fun q hq => hQP q (by simp [hq])) hLrest
    have hcongr : ∀ q ∈ Q',
        (Lrest.filter (fun A => (A &&& P) == sdiffMask P (1 <<< q))).length =
        (L.filter (fun A => (A &&& P) == sdiffMask P (1 <<< q))).length := by
      intro q hq
      have hne_qp : q ≠ p := fun heq => hnd'.1 (heq ▸ hq)
      dsimp only [Lrest, pred]
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro A _
      cases hqeq : ((A &&& P) == sdiffMask P (1 <<< q)) with
      | false => simp
      | true =>
        have hAP : (A &&& P) = sdiffMask P (1 <<< q) := beq_iff_eq.mp hqeq
        have hne_mask : sdiffMask P (1 <<< q) ≠ sdiffMask P (1 <<< p) := fun heq => by
          have hbit := congrArg (memBit p) heq
          rw [@memBit_sdiffMask p P (1 <<< q), @memBit_sdiffMask p P (1 <<< p),
            memBit_one_shiftLeft, memBit_one_shiftLeft, hpP] at hbit
          simp [beq_false_of_ne hne_qp.symm] at hbit
        have : ((A &&& P) == sdiffMask P (1 <<< p)) = false :=
          beq_false_of_ne (hAP ▸ hne_mask)
        simp [this]
    have hmap_eq : Q'.map (fun q => (Lrest.filter (fun A => (A &&& P) == sdiffMask P (1 <<< q))).length) =
        Q'.map (fun q => (L.filter (fun A => (A &&& P) == sdiffMask P (1 <<< q))).length) :=
      List.map_congr_left hcongr
    simp only [List.map_cons, List.sum_cons]
    rw [← hmap_eq]
    dsimp only [Lrest, pred] at ih_rest hsp
    rw [← ih_rest]
    omega

private def pickHit (L : List Nat) (M1 A Bmax : Nat) : Nat :=
  match L with
  | [] => Bmax
  | B :: t => if (sdiffMask M1 A &&& sdiffMask Bmax B) != 0 then B else pickHit t M1 A Bmax

private theorem pickHit_spec (L : List Nat) (M1 A Bmax : Nat)
    (hany : L.any (fun B => (sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = true) :
    pickHit L M1 A Bmax ∈ L ∧ (sdiffMask M1 A &&& sdiffMask Bmax (pickHit L M1 A Bmax)) ≠ 0 := by
  induction L with
  | nil => simp at hany
  | cons B t ih =>
    by_cases h : ((sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = true
    · simp only [pickHit, h, ite_true]
      exact ⟨by simp, by simpa using h⟩
    · have hf : ((sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = false := Bool.eq_false_iff.mpr h
      have hany_t : t.any (fun B => (sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = true := by
        simp only [List.any_cons, hf, Bool.false_or] at hany; exact hany
      obtain ⟨hmem, hne⟩ := ih hany_t
      simp only [pickHit, h]
      exact ⟨by simp [hmem], hne⟩

/-! ## Theorem `layer_freq_id` (§3.0 Three-Layer Frequency Identity) -/

theorem layer_freq_id {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    {z : Nat} (hzT : memBit z (topAvoidPair F x y) = true) :
    let U := unionAll F
    let T := topAvoidPair F x y
    let P := sdiffMask U T
    Int.ofNat ((maskElems P).map (fun p => apCount F T P p z)).sum +
      Int.ofNat (bwCount F T P z) +
      (Int.ofNat t - Int.ofNat (freq F z)) =
    Int.ofNat (avoidG F T P z).length +
      (Int.ofNat t - Int.ofNat (layerG F T P).length - Int.ofNat (maskCard U)) +
      Int.ofNat (errTCount F T z) := by
  intro U T P
  have hnd := hF.1.1.1
  have huc := hF.1.1.2.2.2
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hk3 : maskCard P ≥ 3 := hdim.1
  have hn_eq : maskCard U = maskCard T + maskCard P := hdim.2.2.1
  have hG_nd : (layerG F T P).Nodup := hdim.2.2.2.2.2.2.1
  have hH_nd : ∀ p, (layerH F T P p).Nodup := hdim.2.2.2.2.2.2.2.1
  have hW_nd : (layerW F T P).Nodup := hdim.2.2.2.2.2.2.2.2.1
  have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_or : (T ||| P) = U := hdim.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have htraces := (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).2
  have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_H := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_W := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcoatW := (lem_p1_n32a_coatoms_in_W hF hlen hle hxK hyK hne hnonfull).1
  have ht9 := lem_min5_t_ge_9 hF hlen
  have hfreq_lt : ∀ a, freq F a < F.length := fun a => by have := hle a; omega
  have hzP_false : memBit z P = false := by
    have h1 := congrArg (memBit z) hTP_disj
    rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h1; exact h1
  have hP_ne0 : P ≠ 0 := fun heq => by
    have h0 : maskCard 0 = 0 := by decide
    rw [heq, h0] at hk3; omega
  have hPU : subsetMask P U = true := by
    rw [← hTP_or]; exact subsetMask_or_right T P
  have h_AT_of_disj : ∀ A ∈ F, (A &&& P) = 0 → subsetMask A T = true := fun A hAF hAP => by
    have hAU : subsetMask A U = true := subset_unionAll hAF
    rw [subsetMask_iff]; intro w hw
    have hwU := subsetMask_iff.mp hAU w hw
    rw [← hTP_or, memBit_or] at hwU
    rcases (Bool.or_eq_true _ _).mp hwU with hwT | hwP
    · exact hwT
    · have h1 := congrArg (memBit w) hAP; rw [memBit_and, hw, hwP, memBit_zero] at h1; cases h1
  let Fz := F.filter (fun A => memBit z A)
  have hFz_nd : Fz.Nodup := hnd.filter _
  have hsp1 := length_filter_add_not Fz (fun A => (A &&& P) == 0)
  let Fz_G := Fz.filter (fun A => (A &&& P) == 0)
  let Fz_notG := Fz.filter (fun A => !((A &&& P) == 0))
  have hsp2 := length_filter_add_not Fz_notG (fun A => (A &&& P) == P)
  let Fz_W := Fz_notG.filter (fun A => (A &&& P) == P)
  let Fz_H := Fz_notG.filter (fun A => !((A &&& P) == P))
  -- Piece 1: Fz_G vs layerG
  have hG_eq : Fz_G.length + (avoidG F T P z).length = (layerG F T P).length := by
    have hspG := length_filter_add_not (layerG F T P) (fun S => memBit z S)
    have hiffG : ∀ S, S ∈ Fz_G ↔ S ∈ (layerG F T P).filter (fun S => memBit z S) := by
      intro S
      simp only [Fz_G, Fz, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨⟨hSF, hzS⟩, hSP⟩
        exact ⟨(hG_iff S).mpr ⟨h_AT_of_disj S hSF hSP, hSF⟩, hzS⟩
      · rintro ⟨hSG, hzS⟩
        obtain ⟨hST, hSF⟩ := (hG_iff S).mp hSG
        have hSP : (S &&& P) = 0 := mask_ext.mp fun w => by
          rw [memBit_and, memBit_zero]
          cases hwS : memBit w S with
          | false => rfl
          | true =>
            have h1 := congrArg (memBit w) hTP_disj
            rw [memBit_and, subsetMask_iff.mp hST w hwS, memBit_zero, Bool.true_and] at h1
            simp [h1]
        exact ⟨⟨hSF, hzS⟩, hSP⟩
    have hlen_eq := nodup_length_eq_of_iff (hFz_nd.filter _) (hG_nd.filter _) hiffG
    dsimp only [Fz_G, avoidG] at hspG hlen_eq ⊢; omega
  have hG_le : (avoidG F T P z).length ≤ (layerG F T P).length := by omega
  -- Piece 2: Fz_H vs sum_p (1 + apCount p z)
  have hQp_ne0 : ∀ p, memBit p P = true → sdiffMask P (1 <<< p) ≠ 0 := fun p hpP heq => by
    have hsub : subsetMask (1 <<< p) P = true := by
      rw [subsetMask_iff]; intro w hw; rw [memBit_one_shiftLeft] at hw
      have : w = p := by simpa using hw
      subst this; exact hpP
    have hs := maskCard_sdiff hsub
    have h0 : maskCard 0 = 0 := by decide
    rw [heq, h0, maskCard_one_shiftLeft] at hs; omega
  have hQp_neP : ∀ p, memBit p P = true → sdiffMask P (1 <<< p) ≠ P := fun p hpP heq => by
    have h1 := congrArg (memBit p) heq
    rw [memBit_sdiffMask, memBit_one_shiftLeft, hpP] at h1; simp at h1
  have hH_trace_sum : Fz_H.length = ((maskElems P).map (fun p => 1 + apCount F T P p z)).sum := by
    have hmem_H : ∀ A ∈ Fz_H, ∃ p ∈ maskElems P, (A &&& P) = sdiffMask P (1 <<< p) := by
      intro A hA
      have hA1 := List.mem_filter.mp hA
      have hA2 := List.mem_filter.mp hA1.1
      have hAF := (List.mem_filter.mp hA2.1).1
      rcases htraces A hAF with h0 | ⟨p, hpP, hpeq⟩ | hP
      · exfalso; have : ((A &&& P) == 0) = true := beq_iff_eq.mpr h0
        rw [this] at hA2; simp at hA2
      · exact ⟨p, mem_maskElems.mpr hpP, hpeq⟩
      · exfalso; have : ((A &&& P) == P) = true := beq_iff_eq.mpr hP
        rw [this] at hA1; simp at hA1
    have hsum := sum_trace_filter_eq P (maskElems P) Fz_H (maskElems_nodup P)
      (fun p hp => mem_maskElems.mp hp) hmem_H
    rw [hsum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hpP : memBit p P = true := mem_maskElems.mp hp
    let Fzp := Fz_H.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))
    let Hzp := (layerH F T P p).filter (fun S => memBit z S)
    have hFzp_nd : Fzp.Nodup := ((hFz_nd.filter _).filter _).filter _
    have hHzp_nd : Hzp.Nodup := (hH_nd p).filter _
    have hle1 : Fzp.length ≤ Hzp.length := by
      refine card_le_of_injOn (fun A => A &&& T) hFzp_nd ?_ ?_
      · intro A hA
        have hA1 := List.mem_filter.mp hA
        have hA2 := List.mem_filter.mp hA1.1
        have hA3 := List.mem_filter.mp hA2.1
        have hA4 := List.mem_filter.mp hA3.1
        have hAF := hA4.1; have hzA := hA4.2
        have hAP : (A &&& P) = sdiffMask P (1 <<< p) := beq_iff_eq.mp hA1.2
        have hAT_or := mask_or_of_and_TP hTP_or (subset_unionAll hAF) hAP
        refine List.mem_filter.mpr ⟨(hH_iff p hpP (A &&& T)).mpr ⟨subsetMask_and_right A T, hAT_or.symm ▸ hAF⟩, ?_⟩
        rw [memBit_and, hzA, hzT]; rfl
      · intro A1 hA1 A2 hA2 heq
        have hA1' := List.mem_filter.mp hA1
        have hA2' := List.mem_filter.mp hA2
        have hAP1 : (A1 &&& P) = sdiffMask P (1 <<< p) := beq_iff_eq.mp hA1'.2
        have hAP2 : (A2 &&& P) = sdiffMask P (1 <<< p) := beq_iff_eq.mp hA2'.2
        have hAF1 := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hA1'.1).1).1).1
        have hAF2 := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hA2'.1).1).1).1
        exact mask_eq_of_and_TP hTP_or (subset_unionAll hAF1) (subset_unionAll hAF2) heq (hAP1.trans hAP2.symm)
    have hle2 : Hzp.length ≤ Fzp.length := by
      refine card_le_of_injOn (fun S => S ||| sdiffMask P (1 <<< p)) hHzp_nd ?_ ?_
      · intro S hS
        have hS' := List.mem_filter.mp hS
        obtain ⟨hST, hSF⟩ := (hH_iff p hpP S).mp hS'.1
        have hSP : ((S ||| sdiffMask P (1 <<< p)) &&& P) = sdiffMask P (1 <<< p) := mask_ext.mp fun w => by
          rw [memBit_and, memBit_or, memBit_sdiffMask, memBit_one_shiftLeft]
          by_cases hwT : memBit w T = true
          · have h1 := congrArg (memBit w) hTP_disj
            rw [memBit_and, hwT, memBit_zero, Bool.true_and] at h1; simp [h1]
          · have hwS : memBit w S = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hST w h)
            cases memBit w P <;> simp [hwS]
        have hzS' : memBit z (S ||| sdiffMask P (1 <<< p)) = true := by
          rw [memBit_or, hS'.2, Bool.true_or]
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hSF, hzS'⟩, ?_⟩, ?_⟩, beq_iff_eq.mpr hSP⟩
        · simp [hSP, hQp_ne0 p hpP]
        · simp [hSP, hQp_neP p hpP]
      · intro S1 hS1 S2 hS2 heq
        have hST1 := ((hH_iff p hpP S1).mp (List.mem_filter.mp hS1).1).1
        have hST2 := ((hH_iff p hpP S2).mp (List.mem_filter.mp hS2).1).1
        apply mask_ext.mp; intro w
        have hbit := congrArg (memBit w) heq; rw [memBit_or, memBit_or] at hbit
        by_cases hwT : memBit w T = true
        · have h1 := congrArg (memBit w) hTP_disj; rw [memBit_and, hwT, memBit_zero, Bool.true_and] at h1
          have hq : memBit w (sdiffMask P (1 <<< p)) = false := by rw [memBit_sdiffMask, h1]; rfl
          simpa [hq] using hbit
        · have hw1 : memBit w S1 = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hST1 w h)
          have hw2 : memBit w S2 = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hST2 w h)
          rw [hw1, hw2]
    have hHzp_split : Hzp.length = 1 + apCount F T P p z := by
      have hspH := length_filter_add_not Hzp (fun S => S != T)
      have hT_H' : T ∈ layerH F T P p := hT_H p hpP
      have h1 : (Hzp.filter (fun S => !(S != T))).length = 1 :=
        nodup_filter_singleton_len hHzp_nd (List.mem_filter.mpr ⟨hT_H', hzT⟩) _
          (fun S _ hS => by simpa using hS) (by simp)
      have h2 : (Hzp.filter (fun S => S != T)).length = apCount F T P p z := by
        dsimp only [apCount, layerHMinus, Hzp]
        rw [List.filter_filter, List.filter_filter]
        apply congrArg List.length; apply List.filter_congr; intro S _
        exact Bool.and_comm _ _
      omega
    dsimp only [Fzp, Hzp] at hle1 hle2 hHzp_split
    omega
  rw [list_sum_nat_add, list_sum_nat_const] at hH_trace_sum
  have hP_len : (maskElems P).length = maskCard P := rfl
  rw [hP_len] at hH_trace_sum
  -- Piece 3: Fz_W vs (maskCard T - errTCount F T z) + bwCount F T P z
  let Wz := (layerW F T P).filter (fun S => memBit z S)
  have hWz_nd : Wz.Nodup := hW_nd.filter _
  have hW_eq : Fz_W.length = Wz.length := by
    have hle1 : Fz_W.length ≤ Wz.length := by
      refine card_le_of_injOn (fun A => A &&& T) ((hFz_nd.filter _).filter _) ?_ ?_
      · intro A hA
        have hA1 := List.mem_filter.mp hA
        have hA3 := List.mem_filter.mp (List.mem_filter.mp hA1.1).1
        have hAF := hA3.1; have hzA := hA3.2
        have hAP : (A &&& P) = P := beq_iff_eq.mp hA1.2
        have hAT_or := mask_or_of_and_TP hTP_or (subset_unionAll hAF) hAP
        exact List.mem_filter.mpr ⟨(hW_iff (A &&& T)).mpr ⟨subsetMask_and_right A T, hAT_or.symm ▸ hAF⟩,
          by rw [memBit_and, hzA, hzT]; rfl⟩
      · intro A1 hA1 A2 hA2 heq
        have hA1' := List.mem_filter.mp hA1; have hA2' := List.mem_filter.mp hA2
        have hAP1 : (A1 &&& P) = P := beq_iff_eq.mp hA1'.2
        have hAP2 : (A2 &&& P) = P := beq_iff_eq.mp hA2'.2
        have hAF1 := (List.mem_filter.mp (List.mem_filter.mp hA1'.1).1).1
        have hAF2 := (List.mem_filter.mp (List.mem_filter.mp hA2'.1).1).1
        exact mask_eq_of_and_TP hTP_or (subset_unionAll hAF1) (subset_unionAll hAF2) heq (hAP1.trans hAP2.symm)
    have hle2 : Wz.length ≤ Fz_W.length := by
      refine card_le_of_injOn (fun S => S ||| P) hWz_nd ?_ ?_
      · intro S hS
        have hS' := List.mem_filter.mp hS
        obtain ⟨hST, hSF⟩ := (hW_iff S).mp hS'.1
        have hSP : ((S ||| P) &&& P) = P := mask_ext.mp fun w => by
          rw [memBit_and, memBit_or]; cases memBit w P <;> simp
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hSF, by rw [memBit_or, hS'.2, Bool.true_or]⟩,
          by simp [hSP, hP_ne0]⟩, beq_iff_eq.mpr hSP⟩
      · intro S1 hS1 S2 hS2 heq
        have hST1 := ((hW_iff S1).mp (List.mem_filter.mp hS1).1).1
        have hST2 := ((hW_iff S2).mp (List.mem_filter.mp hS2).1).1
        apply mask_ext.mp; intro w
        have hbit := congrArg (memBit w) heq; rw [memBit_or, memBit_or] at hbit
        by_cases hwT : memBit w T = true
        · have h1 := congrArg (memBit w) hTP_disj; rw [memBit_and, hwT, memBit_zero, Bool.true_and] at h1
          simpa [h1] using hbit
        · have hw1 : memBit w S1 = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hST1 w h)
          have hw2 : memBit w S2 = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hST2 w h)
          rw [hw1, hw2]
    omega
  have hT_W' : T ∈ layerW F T P := hT_W
  have hWz_T : (Wz.filter (fun S => !(S != T))).length = 1 :=
    nodup_filter_singleton_len hWz_nd (List.mem_filter.mpr ⟨hT_W', hzT⟩) _
      (fun S _ hS => by simpa using hS) (by simp)
  let Wz_noT := Wz.filter (fun S => S != T)
  have hspW1 := length_filter_add_not Wz (fun S => S != T)
  have hspW2 := length_filter_add_not Wz_noT (fun S => (maskElems T).any (fun u => S == (maxAvoid F u &&& T)))
  let Wz_coat := Wz_noT.filter (fun S => (maskElems T).any (fun u => S == (maxAvoid F u &&& T)))
  let Wz_bw := Wz_noT.filter (fun S => !((maskElems T).any (fun u => S == (maxAvoid F u &&& T))))
  have hbw_eq : Wz_bw.length = bwCount F T P z := by
    dsimp only [Wz_bw, Wz_noT, Wz, bwCount]
    rw [List.filter_filter, List.filter_filter]
    apply congrArg List.length; apply List.filter_congr; intro S _
    cases memBit z S <;> cases (S != T) <;> cases (maskElems T).any (fun u => S == (maxAvoid F u &&& T)) <;> rfl
  let T_hit := (maskElems T).filter (fun u => u != z && memBit z (maxAvoid F u))
  have hT_hit_nd : T_hit.Nodup := (maskElems_nodup T).filter _
  have hcoat_inj : ∀ u1 ∈ T_hit, ∀ u2 ∈ T_hit, (maxAvoid F u1 &&& T) = (maxAvoid F u2 &&& T) → u1 = u2 := by
    intro u1 hu1 u2 hu2 heq
    have hu1T := mem_maskElems.mp (List.mem_filter.mp hu1).1
    have hu2T := mem_maskElems.mp (List.mem_filter.mp hu2).1
    by_cases h12 : u1 = u2
    · exact h12
    · exfalso
      have hne_C := maxAvoid_ne_of_ne hF (subsetMask_iff.mp hTU u1 hu1T) (subsetMask_iff.mp hTU u2 hu2T) h12
      have hP1 := hcoatW u1 hu1T
      have hP2 := hcoatW u2 hu2T
      have hCu1 := mask_or_of_and_TP hTP_or (subset_unionAll (maxAvoid_mem huc (hfreq_lt u1))) hP1
      have hCu2 := mask_or_of_and_TP hTP_or (subset_unionAll (maxAvoid_mem huc (hfreq_lt u2))) hP2
      exact hne_C (hCu1.symm.trans (congrArg (· ||| P) heq |>.trans hCu2))
  have hcoat_iff : ∀ S, S ∈ T_hit.map (fun u => maxAvoid F u &&& T) ↔ S ∈ Wz_coat := by
    intro S
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' := List.mem_filter.mp hu
      have huT := mem_maskElems.mp hu'.1
      have hzu := (Bool.and_eq_true _ _).mp hu'.2 |>.2
      have hCuF : maxAvoid F u ∈ F := maxAvoid_mem huc (hfreq_lt u)
      have hCu_or := mask_or_of_and_TP hTP_or (subset_unionAll hCuF) (hcoatW u huT)
      have hSW : (maxAvoid F u &&& T) ∈ layerW F T P :=
        (hW_iff _).mpr ⟨subsetMask_and_right _ T, hCu_or.symm ▸ hCuF⟩
      have hneT : (maxAvoid F u &&& T) ≠ T := fun heq => by
        have h1 := congrArg (memBit u) heq
        rw [memBit_and, maxAvoid_avoid, huT, Bool.false_and] at h1; cases h1
      have hzS : memBit z (maxAvoid F u &&& T) = true := by rw [memBit_and, hzu, hzT]; rfl
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hSW, hzS⟩, bne_iff_ne.mpr hneT⟩, ?_⟩
      exact List.any_eq_true.mpr ⟨u, hu'.1, by simp⟩
    · intro hS
      have hS1 := List.mem_filter.mp hS
      have hS2 := List.mem_filter.mp hS1.1
      have hS3 := List.mem_filter.mp hS2.1
      obtain ⟨u, huT_mem, hu_eq⟩ := List.any_eq_true.mp hS1.2
      have hSu : S = (maxAvoid F u &&& T) := beq_iff_eq.mp hu_eq
      subst hSu
      have hzCu : memBit z (maxAvoid F u) = true := by
        have h1 := hS3.2; rw [memBit_and] at h1; exact (Bool.and_eq_true _ _).mp h1 |>.1
      have hne_uz : u ≠ z := fun heq => by subst heq; rw [maxAvoid_avoid] at hzCu; cases hzCu
      exact ⟨u, List.mem_filter.mpr ⟨huT_mem, by simp [bne_iff_ne.mpr hne_uz, hzCu]⟩, rfl⟩
  have hcoat_eq : Wz_coat.length = T_hit.length := by
    have hnd_map := nodup_map_of_injOn hT_hit_nd hcoat_inj
    have h1 := nodup_length_eq_of_iff hnd_map ((hWz_nd.filter _).filter _) hcoat_iff
    rw [List.length_map] at h1; exact h1.symm
  have herr_split : T_hit.length + errTCount F T z = ((maskElems T).filter (fun u => u != z)).length := by
    have hsp := length_filter_add_not ((maskElems T).filter (fun u => u != z)) (fun u => memBit z (maxAvoid F u))
    have hhit : ((maskElems T).filter (fun u => u != z)).filter (fun u => memBit z (maxAvoid F u)) = T_hit := by
      dsimp only [T_hit]; rw [List.filter_filter]
      apply List.filter_congr; intro u _; exact Bool.and_comm _ _
    have herr : ((maskElems T).filter (fun u => u != z)).filter (fun u => !memBit z (maxAvoid F u)) =
        (maskElems T).filter (fun u => u != z && !memBit z (maxAvoid F u)) := by
      rw [List.filter_filter]
      apply List.filter_congr; intro u _; exact Bool.and_comm _ _
    dsimp only [errTCount]; rw [hhit, herr] at hsp; exact hsp
  have hT_z : ((maskElems T).filter (fun u => u != z)).length + 1 = maskCard T := by
    have hsp := length_filter_add_not (maskElems T) (fun u => u != z)
    have h1 : ((maskElems T).filter (fun u => !(u != z))).length = 1 :=
      nodup_filter_singleton_len (maskElems_nodup T) (mem_maskElems.mpr hzT) _
        (fun u _ hu => by simpa using hu) (by simp)
    have hlenT : (maskElems T).length = maskCard T := rfl
    omega
  have herr_le : errTCount F T z + 1 ≤ maskCard T := by omega
  have hsp1' : Fz_G.length + Fz_notG.length = Fz.length := hsp1
  have hsp2' : Fz_W.length + Fz_H.length = Fz_notG.length := hsp2
  have hspW1' : Wz_noT.length + (Wz.filter (fun S => !(S != T))).length = Wz.length := hspW1
  have hspW2' : Wz_coat.length + Wz_bw.length = Wz_noT.length := hspW2
  have hfreq_nat : freq F z =
      ((layerG F T P).length - (avoidG F T P z).length) +
      (maskCard P + ((maskElems P).map (fun p => apCount F T P p z)).sum) +
      ((maskCard T - errTCount F T z) + bwCount F T P z) := by
    change Fz.length = _
    omega
  simp only [Int.ofNat_eq_natCast]
  omega

/-! ## Theorem `layerH_ie_id` (§3.0 Two-Variable IE Identity) -/

theorem layerH_ie_id {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    {p z1 z2 : Nat}
    (hpP : memBit p (sdiffMask (unionAll F) (topAvoidPair F x y)) = true)
    (_hz1T : memBit z1 (topAvoidPair F x y) = true)
    (_hz2T : memBit z2 (topAvoidPair F x y) = true)
    (_hzne : z1 ≠ z2) :
    let T := topAvoidPair F x y
    let P := sdiffMask (unionAll F) T
    Int.ofNat (apCount F T P p z1) + Int.ofNat (apCount F T P p z2) -
      Int.ofNat (x11Count F T P p z1 z2) + Int.ofNat (h00Count F T P p z1 z2) =
    Int.ofNat t - Int.ofNat (layerG F T P).length - 1 + (Int.ofNat t - Int.ofNat (freq F p)) := by
  intro T P
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hH_nd := hdim.2.2.2.2.2.2.2.1 p
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hfreq_p : (layerG F T P).length + (layerH F T P p).length + freq F p = 2 * t := htr.1 p hpP
  have hT_H : T ∈ layerH F T P p := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpP
  have hH_split : (layerHMinus F T P p).length + 1 = (layerH F T P p).length := by
    have hsp := length_filter_add_not (layerH F T P p) (fun A => A != T)
    have h1 : ((layerH F T P p).filter (fun A => !(A != T))).length = 1 :=
      nodup_filter_singleton_len hH_nd hT_H _ (fun A _ hA => by simpa using hA) (by simp)
    dsimp only [layerHMinus]; omega
  let Hm := layerHMinus F T P p
  have hsp1 := length_filter_add_not Hm (fun A => memBit z1 A)
  let Hm0 := Hm.filter (fun A => !memBit z1 A)
  have hsp0 := length_filter_add_not Hm0 (fun A => memBit z2 A)
  let Hm01 := Hm0.filter (fun A => memBit z2 A)
  have h00_eq : (Hm0.filter (fun A => !memBit z2 A)).length = h00Count F T P p z1 z2 := by
    dsimp only [Hm0, h00Count, Hm]; rw [List.filter_filter]
    apply congrArg List.length; apply List.filter_congr; intro A _; exact Bool.and_comm _ _
  have hsp2 := length_filter_add_not (Hm.filter (fun A => memBit z2 A)) (fun A => memBit z1 A)
  have hx11_eq : ((Hm.filter (fun A => memBit z2 A)).filter (fun A => memBit z1 A)).length =
      x11Count F T P p z1 z2 := by
    dsimp only [x11Count, Hm]; rw [List.filter_filter]
  have h01_eq : ((Hm.filter (fun A => memBit z2 A)).filter (fun A => !memBit z1 A)).length = Hm01.length := by
    dsimp only [Hm01, Hm0]; rw [List.filter_filter, List.filter_filter]
    apply congrArg List.length; apply List.filter_congr; intro A _; exact Bool.and_comm _ _
  dsimp only [Hm01, Hm0] at hsp0 h00_eq h01_eq
  dsimp only [Hm] at hsp1 hsp0 hsp2 h00_eq hx11_eq h01_eq
  dsimp only [apCount] at *
  simp only [Int.ofNat_eq_natCast]
  omega

/-! ## Theorem `lem_p1_n34a_collision_ub` (Unconditional Lemma 1.2b / N34a) -/

theorem lem_p1_n34a_collision_ub {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)))
    {p z1 z2 : Nat}
    (hpP : memBit p (sdiffMask (unionAll F) (topAvoidPair F x y)) = true)
    (hz1T : memBit z1 (topAvoidPair F x y) = true)
    (hz2T : memBit z2 (topAvoidPair F x y) = true)
    (hzne : z1 ≠ z2)
    (hb21 : memBit z2 (unionAll (avoidG F (topAvoidPair F x y) (sdiffMask (unionAll F) (topAvoidPair F x y)) z1)) = true) :
    let T := topAvoidPair F x y
    let P := sdiffMask (unionAll F) T
    let s1 := (avoidG F T P z1).length
    let M1 := unionAll (avoidG F T P z1)
    Int.ofNat (h00Count F T P p z1 z2) ≤
      Int.ofNat (apCount F T P p z2) - Int.ofNat (x11Count F T P p z1 z2) +
        (Int.ofNat (maskCard M1) - Int.ofNat s1 + 1) := by
  intro T P s1 M1
  let U := unionAll F
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hH5 := hF.1.2.1
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hG_nd : (layerG F T P).Nodup := hdim.2.2.2.2.2.2.1
  have hH_nd : (layerH F T P p).Nodup := hdim.2.2.2.2.2.2.2.1 p
  have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_or : (T ||| P) = U := hdim.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hP_coat := (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).1
  have hG_uc : UnionClosed (layerG F T P) := htr.2.2.2.2.1
  have hH_uc : UnionClosed (layerH F T P p) := htr.2.2.2.2.2.1 p
  have hGH : ∀ A ∈ layerG F T P, ∀ B ∈ layerH F T P p, (A ||| B) ∈ layerH F T P p :=
    htr.2.2.2.2.2.2.2.2.1 p hpP
  have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpP
  have hT_G : T ∈ layerG F T P := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG_H3 : HeightAtMost (layerG F T P) 3 := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht9 := lem_min5_t_ge_9 hF hlen
  have hfreq_lt_p : freq F p < F.length := by have := hle p; omega
  have hav_ne : avoidG F T P z1 ≠ [] := fun hem => by
    have hM0 : unionAll (avoidG F T P z1) = 0 := by rw [hem]; rfl
    rw [hM0, memBit_zero] at hb21; cases hb21
  have hav_uc : UnionClosed (avoidG F T P z1) := avoidG_unionClosed hG_uc
  have hM1_mem : M1 ∈ avoidG F T P z1 := unionAll_mem hav_ne hav_uc
  have hM1_G : M1 ∈ layerG F T P := (List.mem_filter.mp hM1_mem).1
  have hM1_z1 : memBit z1 M1 = false := by simpa using (List.mem_filter.mp hM1_mem).2
  have hM1_T : subsetMask M1 T = true := ((hG_iff M1).mp hM1_G).1
  have hM1_neT : M1 ≠ T := fun heq => by rw [heq, hz1T] at hM1_z1; cases hM1_z1
  have hM1_strictT : strictSubsetMask M1 T = true := strictSubsetMask_iff.mpr ⟨hM1_neT, hM1_T⟩
  have hzP_false : ∀ z, memBit z T = true → memBit z P = false := fun z hzT => by
    have h1 := congrArg (memBit z) hTP_disj
    rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h1; exact h1
  have hpT_false : memBit p T = false := by
    have h1 := congrArg (memBit p) hTP_disj
    rw [memBit_and, hpP, memBit_zero, Bool.and_true] at h1; exact h1
  let Hp00 := (layerHMinus F T P p).filter (fun A => !memBit z1 A && !memBit z2 A)
  have hHp00_nd : Hp00.Nodup := (hH_nd.filter _).filter _
  have hHp00_len : Hp00.length = h00Count F T P p z1 z2 := rfl
  let Hp01 := (layerHMinus F T P p).filter (fun A => !memBit z1 A && memBit z2 A)
  have hHp01_nd : Hp01.Nodup := (hH_nd.filter _).filter _
  have hHp01_eq : Hp01.length + x11Count F T P p z1 z2 = apCount F T P p z2 := by
    have hsp := length_filter_add_not ((layerHMinus F T P p).filter (fun A => memBit z2 A)) (fun A => memBit z1 A)
    have h1 : (((layerHMinus F T P p).filter (fun A => memBit z2 A)).filter (fun A => memBit z1 A)).length =
        x11Count F T P p z1 z2 := by
      dsimp only [x11Count]; rw [List.filter_filter]
    have h2 : (((layerHMinus F T P p).filter (fun A => memBit z2 A)).filter (fun A => !memBit z1 A)).length =
        Hp01.length := by
      dsimp only [Hp01]; rw [List.filter_filter]
    dsimp only [apCount] at *; omega
  -- Step 1: HeightAtMost Hp00 2
  have hHp00_H2 : HeightAtMost Hp00 2 := by
    intro c hc hch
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
        have hU_F : U ∈ F := unionAll_mem hneF huc
        have hCp_F : Cp ∈ F := by
          have hpc := hP_coat p hpP
          dsimp only [Cp, U]; rw [← hpc]; exact maxAvoid_mem huc hfreq_lt_p
        have hA_H : ∀ A ∈ Hp00, A ∈ layerH F T P p ∧ memBit z1 A = false ∧ memBit z2 A = false := by
          intro A hA
          have h1 := List.mem_filter.mp hA
          have h2 := List.mem_filter.mp h1.1
          have hb := (Bool.and_eq_true _ _).mp h1.2
          exact ⟨h2.1, by simpa using hb.1, by simpa using hb.2⟩
        obtain ⟨hA1H, _, _⟩ := hA_H A1 (hc A1 (by simp))
        obtain ⟨hA2H, _, _⟩ := hA_H A2 (hc A2 (by simp))
        obtain ⟨hA3H, hA3z1, hA3z2⟩ := hA_H A3 (hc A3 (by simp))
        have hA1T := (hH_iff A1).mp hA1H |>.1
        have hA2T := (hH_iff A2).mp hA2H |>.1
        have hA3T := (hH_iff A3).mp hA3H |>.1
        have h1F : (A1 ||| Qp) ∈ F := (hH_iff A1).mp hA1H |>.2
        have h2F : (A2 ||| Qp) ∈ F := (hH_iff A2).mp hA2H |>.2
        have h3F : (A3 ||| Qp) ∈ F := (hH_iff A3).mp hA3H |>.2
        have h3M_H : (A3 ||| M1) ∈ layerH F T P p := by
          rw [Nat.or_comm]; exact hGH M1 hM1_G A3 hA3H
        have h3MF : ((A3 ||| M1) ||| Qp) ∈ F := (hH_iff (A3 ||| M1)).mp h3M_H |>.2
        have hstrict_Q : ∀ A B, subsetMask A T = true → subsetMask B T = true →
            strictSubsetMask A B = true → strictSubsetMask (A ||| Qp) (B ||| Qp) = true := by
          intro A B hAT hBT hAB
          rw [strictSubsetMask_iff] at hAB ⊢
          refine ⟨fun heq => hAB.1 (mask_ext.mp fun w => ?_), ?_⟩
          · have h1 := congrArg (memBit w) heq; rw [memBit_or, memBit_or] at h1
            by_cases hwT : memBit w T = true
            · have h2 := congrArg (memBit w) hTP_disj; rw [memBit_and, hwT, memBit_zero, Bool.true_and] at h2
              have hq : memBit w Qp = false := by dsimp only [Qp]; rw [memBit_sdiffMask, h2]; rfl
              simpa [hq] using h1
            · have ha : memBit w A = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hAT w h)
              have hb : memBit w B = false := Bool.eq_false_iff.mpr fun h => hwT (subsetMask_iff.mp hBT w h)
              rw [ha, hb]
          · rw [or_subsetMask_iff]
            exact ⟨subsetMask_trans hAB.2 (subsetMask_or_left B Qp), subsetMask_or_right B Qp⟩
        have hs12 := hstrict_Q A1 A2 hA1T hA2T h12
        have hs23 := hstrict_Q A2 A3 hA2T hA3T h23
        have hz2Q : memBit z2 Qp = false := by
          dsimp only [Qp]; rw [memBit_sdiffMask, hzP_false z2 hz2T]; rfl
        have hz1Q : memBit z1 Qp = false := by
          dsimp only [Qp]; rw [memBit_sdiffMask, hzP_false z1 hz1T]; rfl
        have hs3M : strictSubsetMask (A3 ||| Qp) ((A3 ||| M1) ||| Qp) = true := by
          rw [strictSubsetMask_iff]
          refine ⟨fun heq => ?_, ?_⟩
          · have h1 := congrArg (memBit z2) heq
            rw [memBit_or, memBit_or, memBit_or, hA3z2, hz2Q, hb21] at h1; simp at h1
          · rw [or_subsetMask_iff]
            exact ⟨subsetMask_trans (subsetMask_or_left A3 M1) (subsetMask_or_left _ Qp),
              subsetMask_or_right _ Qp⟩
        have hsMC : strictSubsetMask ((A3 ||| M1) ||| Qp) Cp = true := by
          rw [strictSubsetMask_iff]
          refine ⟨fun heq => ?_, ?_⟩
          · have hz1U : memBit z1 U = true := subsetMask_iff.mp hTU z1 hz1T
            have hz1C : memBit z1 Cp = true := by
              dsimp only [Cp]; rw [memBit_sdiffMask, memBit_one_shiftLeft, hz1U]
              have hzp : z1 ≠ p := fun he => by subst he; rw [hzP_false z1 hz1T] at hpP; cases hpP
              simp [beq_false_of_ne hzp]
            have h1 := congrArg (memBit z1) heq
            rw [memBit_or, memBit_or, hA3z1, hM1_z1, hz1Q, hz1C] at h1; cases h1
          · rw [subsetMask_iff]; intro w hw
            have hwU : memBit w U = true := by
              have h3MU : subsetMask ((A3 ||| M1) ||| Qp) U = true := by
                rw [or_subsetMask_iff, or_subsetMask_iff]
                refine ⟨⟨subsetMask_trans hA3T hTU, subsetMask_trans hM1_T hTU⟩, ?_⟩
                rw [subsetMask_iff]; intro v hv
                dsimp only [Qp] at hv; rw [memBit_sdiffMask] at hv
                have hvP := (Bool.and_eq_true _ _).mp hv |>.1
                rw [← hTP_or, memBit_or]; simp [hvP]
              exact subsetMask_iff.mp h3MU w hw
            have hwp : memBit w (1 <<< p) = false := by
              rw [memBit_one_shiftLeft]
              by_cases hwp_eq : w = p
              · subst hwp_eq
                have hwA : memBit w A3 = false := Bool.eq_false_iff.mpr fun h =>
                  by rw [subsetMask_iff.mp hA3T w h] at hpT_false; cases hpT_false
                have hwM : memBit w M1 = false := Bool.eq_false_iff.mpr fun h =>
                  by rw [subsetMask_iff.mp hM1_T w h] at hpT_false; cases hpT_false
                have hwQ : memBit w Qp = false := by
                  dsimp only [Qp]; rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp
                rw [memBit_or, memBit_or, hwA, hwM, hwQ] at hw; cases hw
              · simp [beq_false_of_ne hwp_eq]
            dsimp only [Cp]; rw [memBit_sdiffMask, hwU, hwp]; rfl
        have hsCU : strictSubsetMask Cp U = true := by
          rw [strictSubsetMask_iff]
          refine ⟨fun heq => ?_, ?_⟩
          · have hpU : memBit p U = true := by rw [← hTP_or, memBit_or, hpP, Bool.or_true]
            have h1 := congrArg (memBit p) heq
            dsimp only [Cp] at h1; rw [memBit_sdiffMask, memBit_one_shiftLeft, hpU] at h1; simp at h1
          · rw [subsetMask_iff]; intro w hw
            dsimp only [Cp] at hw; rw [memBit_sdiffMask] at hw; exact (Bool.and_eq_true _ _).mp hw |>.1
        have h6 : StrictChain [A1 ||| Qp, A2 ||| Qp, A3 ||| Qp, (A3 ||| M1) ||| Qp, Cp, U] :=
          StrictChain.cons hs12 (StrictChain.cons hs23 (StrictChain.cons hs3M
            (StrictChain.cons hsMC (StrictChain.cons hsCU (StrictChain.singleton U)))))
        have hmem6 : ∀ W ∈ ([A1 ||| Qp, A2 ||| Qp, A3 ||| Qp, (A3 ||| M1) ||| Qp, Cp, U] : List Nat), W ∈ F := by
          intro W hW; simp only [List.mem_cons] at hW
          rcases hW with rfl | rfl | rfl | rfl | rfl | h6_end
          · exact h1F
          · exact h2F
          · exact h3F
          · exact h3MF
          · exact hCp_F
          · simp at h6_end; subst h6_end; exact hU_F
        have hle5 := hH5 _ hmem6 h6
        simp at hle5
  -- Step 2: Empty Hp00 base case
  by_cases hem00 : Hp00 = []
  · have h00_0 : h00Count F T P p z1 z2 = 0 := by rw [← hHp00_len, hem00]; rfl
    have hs1_le := (avoidG_len_le hG_nd hG_uc hT_G hG_H3 hG_iff hz1T).2.2
    dsimp only [s1, M1] at hs1_le ⊢
    rw [h00_0]; simp only [Int.ofNat_eq_natCast]; omega
  -- Step 3 & 4: Nonempty Hp00
  have hHp00_uc : UnionClosed Hp00 := by
    intro A hA B hB
    have hA1 := List.mem_filter.mp hA; have hB1 := List.mem_filter.mp hB
    have hA2 := List.mem_filter.mp hA1.1; have hB2 := List.mem_filter.mp hB1.1
    have hAz := (Bool.and_eq_true _ _).mp hA1.2; have hBz := (Bool.and_eq_true _ _).mp hB1.2
    have hABz1 : memBit z1 (A ||| B) = false := by
      rw [memBit_or]; have h1 : memBit z1 A = false := by simpa using hAz.1
      have h2 : memBit z1 B = false := by simpa using hBz.1
      simp [h1, h2]
    have hABz2 : memBit z2 (A ||| B) = false := by
      rw [memBit_or]; have h1 : memBit z2 A = false := by simpa using hAz.2
      have h2 : memBit z2 B = false := by simpa using hBz.2
      simp [h1, h2]
    have hneT : (A ||| B) ≠ T := fun heq => by rw [heq, hz1T] at hABz1; cases hABz1
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hH_uc A hA2.1 B hB2.1, bne_iff_ne.mpr hneT⟩,
      by simp [hABz1, hABz2]⟩
  let Bmax := unionAll Hp00
  have hBmax_mem : Bmax ∈ Hp00 := unionAll_mem hem00 hHp00_uc
  have hphi_mem : ∀ B ∈ Hp00, (B ||| M1) ∈ Hp01 := by
    intro B hB
    have hB1 := List.mem_filter.mp hB
    have hB2 := List.mem_filter.mp hB1.1
    have hBz := (Bool.and_eq_true _ _).mp hB1.2
    have hBz1 : memBit z1 B = false := by simpa using hBz.1
    have hBM_H : (B ||| M1) ∈ layerH F T P p := by
      rw [Nat.or_comm]; exact hGH M1 hM1_G B hB2.1
    have hBM_z1 : memBit z1 (B ||| M1) = false := by rw [memBit_or, hBz1, hM1_z1]; rfl
    have hBM_z2 : memBit z2 (B ||| M1) = true := by rw [memBit_or, hb21, Bool.or_true]
    have hneT : (B ||| M1) ≠ T := fun heq => by rw [heq, hz1T] at hBM_z1; cases hBM_z1
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBM_H, bne_iff_ne.mpr hneT⟩,
      by simp [hBM_z1, hBM_z2]⟩
  let H_inj := Hp00.filter (fun B => (B ||| M1) != (Bmax ||| M1))
  let H_coll := Hp00.filter (fun B => (B != Bmax) && ((B ||| M1) == (Bmax ||| M1)))
  have hHp00_split : Hp00.length = H_inj.length + 1 + H_coll.length := by
    have hsp1 := length_filter_add_not Hp00 (fun B => (B ||| M1) != (Bmax ||| M1))
    let H_eq := Hp00.filter (fun B => !((B ||| M1) != (Bmax ||| M1)))
    have hsp2 := length_filter_add_not H_eq (fun B => B != Bmax)
    have hBmax_eq : (H_eq.filter (fun B => !(B != Bmax))).length = 1 :=
      nodup_filter_singleton_len (hHp00_nd.filter _) (List.mem_filter.mpr ⟨hBmax_mem, by simp⟩)
        _ (fun B _ hB => by simpa using hB) (by simp)
    have hcoll_eq : (H_eq.filter (fun B => B != Bmax)).length = H_coll.length := by
      dsimp only [H_eq, H_coll]; rw [List.filter_filter]
      apply congrArg List.length; apply List.filter_congr; intro B _
      simp only [bne, Bool.not_not]
    have hsp1' : H_inj.length + H_eq.length = Hp00.length := hsp1
    have hsp2' : (H_eq.filter (fun B => B != Bmax)).length + (H_eq.filter (fun B => !(B != Bmax))).length = H_eq.length := hsp2
    omega
  have hH_inj_on : ∀ B1 ∈ H_inj, ∀ B2 ∈ H_inj, (B1 ||| M1) = (B2 ||| M1) → B1 = B2 := by
    intro B1 hB1 B2 hB2 heq
    by_cases h12 : B1 = B2
    · exact h12
    · exfalso
      have hB1' := List.mem_filter.mp hB1; have hB2' := List.mem_filter.mp hB2
      have hB12 : (B1 ||| B2) ∈ Hp00 := hHp00_uc B1 hB1'.1 B2 hB2'.1
      have hB12_M : ((B1 ||| B2) ||| M1) ≠ (Bmax ||| M1) := by
        have hor_assoc : ((B1 ||| B2) ||| M1) = ((B1 ||| M1) ||| (B2 ||| M1)) := mask_ext.mp fun w => by
          rw [memBit_or, memBit_or, memBit_or, memBit_or, memBit_or]; cases memBit w B1 <;> cases memBit w B2 <;> cases memBit w M1 <;> rfl
        rw [hor_assoc, ← heq, Nat.or_self]
        exact bne_iff_ne.mp hB1'.2
      have hB12_ne : (B1 ||| B2) ≠ Bmax := fun h => hB12_M (congrArg (· ||| M1) h)
      have hs_top : strictSubsetMask (B1 ||| B2) Bmax = true :=
        strictSubsetMask_iff.mpr ⟨hB12_ne, subset_unionAll hB12⟩
      by_cases hB1_eq : B1 = B1 ||| B2
      · have hB2_ne : B2 ≠ B1 ||| B2 := fun h => h12 (hB1_eq.trans h.symm)
        have h3 : StrictChain [B2, B1 ||| B2, Bmax] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨hB2_ne, subsetMask_or_right B1 B2⟩)
            (StrictChain.cons hs_top (StrictChain.singleton Bmax))
        have hmem3 : ∀ B ∈ ([B2, B1 ||| B2, Bmax] : List Nat), B ∈ Hp00 := fun B hB => by
          simp only [List.mem_cons] at hB
          rcases hB with rfl | rfl | h3_end
          · exact hB2'.1
          · exact hB12
          · simp at h3_end; subst h3_end; exact hBmax_mem
        have hle2 := hHp00_H2 _ hmem3 h3; simp at hle2
      · have h3 : StrictChain [B1, B1 ||| B2, Bmax] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨hB1_eq, subsetMask_or_left B1 B2⟩)
            (StrictChain.cons hs_top (StrictChain.singleton Bmax))
        have hmem3 : ∀ B ∈ ([B1, B1 ||| B2, Bmax] : List Nat), B ∈ Hp00 := fun B hB => by
          simp only [List.mem_cons] at hB
          rcases hB with rfl | rfl | h3_end
          · exact hB1'.1
          · exact hB12
          · simp at h3_end; subst h3_end; exact hBmax_mem
        have hle2 := hHp00_H2 _ hmem3 h3; simp at hle2
  -- Split avoidG into M1, Aplus, and at most 1 element avoiding z2
  let Aplus := (avoidG F T P z1).filter (fun A => (A != M1) && memBit z2 A)
  have hAplus_nd : Aplus.Nodup := (avoidG_nodup hG_nd).filter _
  have hs1_bound : s1 ≤ Aplus.length + 2 := by
    have hsp1 := length_filter_add_not (avoidG F T P z1) (fun A => A != M1)
    have hM1_len : ((avoidG F T P z1).filter (fun A => !(A != M1))).length = 1 :=
      nodup_filter_singleton_len (avoidG_nodup hG_nd) hM1_mem _
        (fun A _ hA => by simpa using hA) (by simp)
    let G_rem := (avoidG F T P z1).filter (fun A => A != M1)
    have hsp2 := length_filter_add_not G_rem (fun A => memBit z2 A)
    let G_rem0 := G_rem.filter (fun A => !memBit z2 A)
    have hAplus_eq : (G_rem.filter (fun A => memBit z2 A)).length = Aplus.length := by
      dsimp only [G_rem, Aplus]; rw [List.filter_filter]
      apply congrArg List.length; apply List.filter_congr; intro A _; exact Bool.and_comm _ _
    have hrem0_le1 : G_rem0.length ≤ 1 := by
      have hnd_rem0 : G_rem0.Nodup := ((avoidG_nodup hG_nd).filter _).filter _
      have hget : ∀ A ∈ G_rem0, A ∈ avoidG F T P z1 ∧ A ≠ M1 ∧ memBit z2 A = false := by
        intro A hA
        have h1 := List.mem_filter.mp hA; have h2 := List.mem_filter.mp h1.1
        exact ⟨h2.1, bne_iff_ne.mp h2.2, by simpa using h1.2⟩
      exact Classical.byContradiction fun hgt => by
        have hge2 : G_rem0.length ≥ 2 := by omega
        match hL : G_rem0 with
        | [] => simp at hge2
        | [_] => simp at hge2
        | A1 :: A2 :: _ =>
          have hne12 : A1 ≠ A2 := fun heq => by
            subst heq; exact (List.nodup_cons.mp hnd_rem0).1 (by simp)
          obtain ⟨hA1_av, _, hA1_z2⟩ := hget A1 (by simp)
          obtain ⟨hA2_av, _, hA2_z2⟩ := hget A2 (by simp)
          have hA12_av : (A1 ||| A2) ∈ avoidG F T P z1 := hav_uc A1 hA1_av A2 hA2_av
          have hA12_z2 : memBit z2 (A1 ||| A2) = false := by rw [memBit_or, hA1_z2, hA2_z2]; rfl
          have hA12_neM1 : (A1 ||| A2) ≠ M1 := fun heq => by rw [heq, hb21] at hA12_z2; cases hA12_z2
          have hs_M1 : strictSubsetMask (A1 ||| A2) M1 = true :=
            strictSubsetMask_iff.mpr ⟨hA12_neM1, subset_unionAll hA12_av⟩
          have hA1_G : A1 ∈ layerG F T P := (List.mem_filter.mp hA1_av).1
          have hA2_G : A2 ∈ layerG F T P := (List.mem_filter.mp hA2_av).1
          have hA12_G : (A1 ||| A2) ∈ layerG F T P := (List.mem_filter.mp hA12_av).1
          by_cases h1 : A1 = A1 ||| A2
          · have h2 : A2 ≠ A1 ||| A2 := fun heq => hne12 (h1.trans heq.symm)
            have h4 : StrictChain [A2, A1 ||| A2, M1, T] :=
              StrictChain.cons (strictSubsetMask_iff.mpr ⟨h2, subsetMask_or_right A1 A2⟩)
                (StrictChain.cons hs_M1 (StrictChain.cons hM1_strictT (StrictChain.singleton T)))
            have hmem4 : ∀ G ∈ ([A2, A1 ||| A2, M1, T] : List Nat), G ∈ layerG F T P := fun G hG => by
              simp only [List.mem_cons] at hG
              rcases hG with rfl | rfl | rfl | h4_end
              · exact hA2_G
              · exact hA12_G
              · exact hM1_G
              · simp at h4_end; subst h4_end; exact hT_G
            have hle3 := hG_H3 _ hmem4 h4; simp at hle3
          · have h4 : StrictChain [A1, A1 ||| A2, M1, T] :=
              StrictChain.cons (strictSubsetMask_iff.mpr ⟨h1, subsetMask_or_left A1 A2⟩)
                (StrictChain.cons hs_M1 (StrictChain.cons hM1_strictT (StrictChain.singleton T)))
            have hmem4 : ∀ G ∈ ([A1, A1 ||| A2, M1, T] : List Nat), G ∈ layerG F T P := fun G hG => by
              simp only [List.mem_cons] at hG
              rcases hG with rfl | rfl | rfl | h4_end
              · exact hA1_G
              · exact hA12_G
              · exact hM1_G
              · simp at h4_end; subst h4_end; exact hT_G
            have hle3 := hG_H3 _ hmem4 h4; simp at hle3
    have hsp1' : G_rem.length + ((avoidG F T P z1).filter (fun A => !(A != M1))).length = s1 := hsp1
    have hsp2' : (G_rem.filter (fun A => memBit z2 A)).length + G_rem0.length = G_rem.length := hsp2
    omega
  -- Disjointness & nonemptiness of complements in Aplus and H_coll
  have hAplus_prop : ∀ A ∈ Aplus, A ∈ avoidG F T P z1 ∧ A ≠ M1 ∧ memBit z2 A = true ∧
      sdiffMask M1 A ≠ 0 ∧ subsetMask (sdiffMask M1 A) (sdiffMask M1 (1 <<< z2)) = true := by
    intro A hA
    have hA1 := List.mem_filter.mp hA
    have hAb := (Bool.and_eq_true _ _).mp hA1.2
    have hneM1 : A ≠ M1 := bne_iff_ne.mp hAb.1
    have hsubM1 : subsetMask A M1 = true := subset_unionAll hA1.1
    have hne0 : sdiffMask M1 A ≠ 0 := fun heq => hneM1 <| subsetMask_antisymm hsubM1 <|
      subsetMask_iff.mpr fun w hw => Classical.byContradiction fun hna => by
        have hna' : memBit w A = false := Bool.eq_false_iff.mpr hna
        have h1 := congrArg (memBit w) heq
        rw [memBit_sdiffMask, memBit_zero, hw, hna'] at h1; cases h1
    have hsub_z2 : subsetMask (sdiffMask M1 A) (sdiffMask M1 (1 <<< z2)) = true := by
      rw [subsetMask_iff]; intro w hw
      rw [memBit_sdiffMask] at hw
      have hw1 := (Bool.and_eq_true _ _).mp hw
      have hne_wz : w ≠ z2 := fun heq => by subst heq; rw [hAb.2] at hw1; simp at hw1
      rw [memBit_sdiffMask, memBit_one_shiftLeft, hw1.1, beq_false_of_ne hne_wz]; rfl
    exact ⟨hA1.1, hneM1, hAb.2, hne0, hsub_z2⟩
  have hAplus_disj : ∀ A1 ∈ Aplus, ∀ A2 ∈ Aplus, A1 ≠ A2 → (sdiffMask M1 A1 &&& sdiffMask M1 A2) = 0 := by
    intro A1 hA1 A2 hA2 hne12
    exact Classical.byContradiction fun hne0 => by
      obtain ⟨u, hu⟩ := exists_memBit_of_ne_zero hne0
      rw [memBit_and, memBit_sdiffMask, memBit_sdiffMask] at hu
      have hu1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hu).1
      have hu2 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hu).2
      have hA1_av := (hAplus_prop A1 hA1).1
      have hA2_av := (hAplus_prop A2 hA2).1
      have hA12_av : (A1 ||| A2) ∈ avoidG F T P z1 := hav_uc A1 hA1_av A2 hA2_av
      have hu12 : memBit u (A1 ||| A2) = false := by
        rw [memBit_or]; have h1 : memBit u A1 = false := by simpa using hu1.2
        have h2 : memBit u A2 = false := by simpa using hu2.2
        simp [h1, h2]
      have hneM1 : (A1 ||| A2) ≠ M1 := fun heq => by rw [heq, hu1.1] at hu12; cases hu12
      have hs_M1 : strictSubsetMask (A1 ||| A2) M1 = true :=
        strictSubsetMask_iff.mpr ⟨hneM1, subset_unionAll hA12_av⟩
      have hA1_G : A1 ∈ layerG F T P := (List.mem_filter.mp hA1_av).1
      have hA2_G : A2 ∈ layerG F T P := (List.mem_filter.mp hA2_av).1
      have hA12_G : (A1 ||| A2) ∈ layerG F T P := (List.mem_filter.mp hA12_av).1
      by_cases h1 : A1 = A1 ||| A2
      · have h2 : A2 ≠ A1 ||| A2 := fun heq => hne12 (h1.trans heq.symm)
        have h4 : StrictChain [A2, A1 ||| A2, M1, T] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨h2, subsetMask_or_right A1 A2⟩)
            (StrictChain.cons hs_M1 (StrictChain.cons hM1_strictT (StrictChain.singleton T)))
        have hmem4 : ∀ G ∈ ([A2, A1 ||| A2, M1, T] : List Nat), G ∈ layerG F T P := fun G hG => by
          simp only [List.mem_cons] at hG
          rcases hG with rfl | rfl | rfl | h4_end
          · exact hA2_G
          · exact hA12_G
          · exact hM1_G
          · simp at h4_end; subst h4_end; exact hT_G
        have hle3 := hG_H3 _ hmem4 h4; simp at hle3
      · have h4 : StrictChain [A1, A1 ||| A2, M1, T] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨h1, subsetMask_or_left A1 A2⟩)
            (StrictChain.cons hs_M1 (StrictChain.cons hM1_strictT (StrictChain.singleton T)))
        have hmem4 : ∀ G ∈ ([A1, A1 ||| A2, M1, T] : List Nat), G ∈ layerG F T P := fun G hG => by
          simp only [List.mem_cons] at hG
          rcases hG with rfl | rfl | rfl | h4_end
          · exact hA1_G
          · exact hA12_G
          · exact hM1_G
          · simp at h4_end; subst h4_end; exact hT_G
        have hle3 := hG_H3 _ hmem4 h4; simp at hle3
  have hHcoll_prop : ∀ B ∈ H_coll, B ∈ Hp00 ∧ B ≠ Bmax ∧ (B ||| M1) = (Bmax ||| M1) ∧
      sdiffMask Bmax B ≠ 0 ∧ subsetMask (sdiffMask Bmax B) (sdiffMask M1 (1 <<< z2)) = true := by
    intro B hB
    have hB1 := List.mem_filter.mp hB
    have hBb := (Bool.and_eq_true _ _).mp hB1.2
    have hneB : B ≠ Bmax := bne_iff_ne.mp hBb.1
    have heqM : (B ||| M1) = (Bmax ||| M1) := beq_iff_eq.mp hBb.2
    have hsubB : subsetMask B Bmax = true := subset_unionAll hB1.1
    have hne0 : sdiffMask Bmax B ≠ 0 := fun heq => hneB <| subsetMask_antisymm hsubB <|
      subsetMask_iff.mpr fun w hw => Classical.byContradiction fun hnB => by
        have hnB' : memBit w B = false := Bool.eq_false_iff.mpr hnB
        have h1 := congrArg (memBit w) heq
        rw [memBit_sdiffMask, memBit_zero, hw, hnB'] at h1; cases h1
    have hBmax_z2 : memBit z2 Bmax = false := by
      have h1 := List.mem_filter.mp hBmax_mem
      have hb := (Bool.and_eq_true _ _).mp h1.2
      simpa using hb.2
    have hsub_z2 : subsetMask (sdiffMask Bmax B) (sdiffMask M1 (1 <<< z2)) = true := by
      rw [subsetMask_iff]; intro w hw
      rw [memBit_sdiffMask] at hw
      have hw1 := (Bool.and_eq_true _ _).mp hw
      have hwB_f : memBit w B = false := by simpa using hw1.2
      have hbit := congrArg (memBit w) heqM
      rw [memBit_or, memBit_or, hw1.1, hwB_f, Bool.true_or, Bool.false_or] at hbit
      have hne_wz : w ≠ z2 := fun heq => by subst heq; rw [hBmax_z2] at hw1; cases hw1.1
      rw [memBit_sdiffMask, memBit_one_shiftLeft, ← hbit, beq_false_of_ne hne_wz]; simp
    exact ⟨hB1.1, hneB, heqM, hne0, hsub_z2⟩
  have hHcoll_disj : ∀ B1 ∈ H_coll, ∀ B2 ∈ H_coll, B1 ≠ B2 → (sdiffMask Bmax B1 &&& sdiffMask Bmax B2) = 0 := by
    intro B1 hB1 B2 hB2 hne12
    exact Classical.byContradiction fun hne0 => by
      obtain ⟨u, hu⟩ := exists_memBit_of_ne_zero hne0
      rw [memBit_and, memBit_sdiffMask, memBit_sdiffMask] at hu
      have hu1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hu).1
      have hu2 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hu).2
      have hB1_0 := (hHcoll_prop B1 hB1).1
      have hB2_0 := (hHcoll_prop B2 hB2).1
      have hB12 : (B1 ||| B2) ∈ Hp00 := hHp00_uc B1 hB1_0 B2 hB2_0
      have hu12 : memBit u (B1 ||| B2) = false := by
        rw [memBit_or]; have h1 : memBit u B1 = false := by simpa using hu1.2
        have h2 : memBit u B2 = false := by simpa using hu2.2
        simp [h1, h2]
      have hneB : (B1 ||| B2) ≠ Bmax := fun heq => by rw [heq, hu1.1] at hu12; cases hu12
      have hs_top : strictSubsetMask (B1 ||| B2) Bmax = true :=
        strictSubsetMask_iff.mpr ⟨hneB, subset_unionAll hB12⟩
      by_cases h1 : B1 = B1 ||| B2
      · have h2 : B2 ≠ B1 ||| B2 := fun heq => hne12 (h1.trans heq.symm)
        have h3 : StrictChain [B2, B1 ||| B2, Bmax] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨h2, subsetMask_or_right B1 B2⟩)
            (StrictChain.cons hs_top (StrictChain.singleton Bmax))
        have hmem3 : ∀ B ∈ ([B2, B1 ||| B2, Bmax] : List Nat), B ∈ Hp00 := fun B hB => by
          simp only [List.mem_cons] at hB
          rcases hB with rfl | rfl | h3_end
          · exact hB2_0
          · exact hB12
          · simp at h3_end; subst h3_end; exact hBmax_mem
        have hle2 := hHp00_H2 _ hmem3 h3; simp at hle2
      · have h3 : StrictChain [B1, B1 ||| B2, Bmax] :=
          StrictChain.cons (strictSubsetMask_iff.mpr ⟨h1, subsetMask_or_left B1 B2⟩)
            (StrictChain.cons hs_top (StrictChain.singleton Bmax))
        have hmem3 : ∀ B ∈ ([B1, B1 ||| B2, Bmax] : List Nat), B ∈ Hp00 := fun B hB => by
          simp only [List.mem_cons] at hB
          rcases hB with rfl | rfl | h3_end
          · exact hB1_0
          · exact hB12
          · simp at h3_end; subst h3_end; exact hBmax_mem
        have hle2 := hHp00_H2 _ hmem3 h3; simp at hle2
  -- Split Aplus into Aplus_miss and Aplus_clean
  let isMiss : Nat → Bool := fun A =>
    !(subsetMask (sdiffMask M1 A) Bmax) || H_coll.any (fun B => (sdiffMask M1 A &&& sdiffMask Bmax B) != 0)
  have hspA := length_filter_add_not Aplus isMiss
  let Aplus_miss := Aplus.filter isMiss
  let Aplus_clean := Aplus.filter (fun A => !isMiss A)
  -- Bound 1: H_coll.length + Aplus_clean.length <= maskCard M1 - 1
  have hclean_disj_coll : ∀ A ∈ Aplus_clean, ∀ B ∈ H_coll, (sdiffMask M1 A &&& sdiffMask Bmax B) = 0 := by
    intro A hA B hB
    have hA' := List.mem_filter.mp hA
    have hnf : isMiss A = false := by simpa using hA'.2
    have hany_f : H_coll.any (fun B => (sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = false := by
      dsimp only [isMiss] at hnf; exact (Bool.or_eq_false_iff.mp hnf).2
    exact Classical.byContradiction fun hne0 => by
      have ht : H_coll.any (fun B => (sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = true :=
        List.any_eq_true.mpr ⟨B, hB, bne_iff_ne.mpr hne0⟩
      rw [hany_f] at ht; cases ht
  let L_disj := (H_coll.map (fun B => sdiffMask Bmax B)) ++ (Aplus_clean.map (fun A => sdiffMask M1 A))
  have hL_coll_nd : (H_coll.map (fun B => sdiffMask Bmax B)).Nodup := by
    refine nodup_map_of_injOn (hHp00_nd.filter _) fun B1 hB1 B2 hB2 heq => ?_
    exact Classical.byContradiction fun hne12 => by
      have h0 := hHcoll_disj B1 hB1 B2 hB2 hne12
      rw [← heq, Nat.and_self] at h0
      exact (hHcoll_prop B1 hB1).2.2.2.1 h0
  have hL_clean_nd : (Aplus_clean.map (fun A => sdiffMask M1 A)).Nodup := by
    refine nodup_map_of_injOn (hAplus_nd.filter _) fun A1 hA1 A2 hA2 heq => ?_
    exact Classical.byContradiction fun hne12 => by
      have h0 := hAplus_disj A1 (List.mem_filter.mp hA1).1 A2 (List.mem_filter.mp hA2).1 hne12
      rw [← heq, Nat.and_self] at h0
      exact (hAplus_prop A1 (List.mem_filter.mp hA1).1).2.2.2.1 h0
  have hL_disj_nd : L_disj.Nodup := by
    rw [List.nodup_append]
    refine ⟨hL_coll_nd, hL_clean_nd, fun d hd1 d' hd2 heq => ?_⟩
    subst heq
    rw [List.mem_map] at hd1 hd2
    rcases hd1 with ⟨B, hB, rfl⟩; rcases hd2 with ⟨A, hA, heq⟩
    have h0 := hclean_disj_coll A hA B hB
    rw [heq, Nat.and_self] at h0
    exact (hHcoll_prop B hB).2.2.2.1 h0
  have hL_pack : L_disj.length ≤ maskCard (sdiffMask M1 (1 <<< z2)) := by
    refine pairwise_disjoint_masks_le L_disj (sdiffMask M1 (1 <<< z2)) hL_disj_nd ?_ ?_ ?_
    · intro d hd
      rw [List.mem_append, List.mem_map, List.mem_map] at hd
      rcases hd with ⟨B, hB, rfl⟩ | ⟨A, hA, rfl⟩
      · exact (hHcoll_prop B hB).2.2.2.1
      · exact (hAplus_prop A (List.mem_filter.mp hA).1).2.2.2.1
    · intro d hd
      rw [List.mem_append, List.mem_map, List.mem_map] at hd
      rcases hd with ⟨B, hB, rfl⟩ | ⟨A, hA, rfl⟩
      · exact (hHcoll_prop B hB).2.2.2.2
      · exact (hAplus_prop A (List.mem_filter.mp hA).1).2.2.2.2
    · intro d1 hd1 d2 hd2 hne12
      rw [List.mem_append, List.mem_map, List.mem_map] at hd1 hd2
      rcases hd1 with ⟨B1, hB1, rfl⟩ | ⟨A1, hA1, rfl⟩ <;>
        rcases hd2 with ⟨B2, hB2, rfl⟩ | ⟨A2, hA2, rfl⟩
      · exact hHcoll_disj B1 hB1 B2 hB2 (fun heq => hne12 (by subst heq; rfl))
      · rw [Nat.and_comm]; exact hclean_disj_coll A2 hA2 B1 hB1
      · exact hclean_disj_coll A1 hA1 B2 hB2
      · exact hAplus_disj A1 (List.mem_filter.mp hA1).1 A2 (List.mem_filter.mp hA2).1
          (fun heq => hne12 (by subst heq; rfl))
  have hM1_card_z2 : maskCard (sdiffMask M1 (1 <<< z2)) + 1 = maskCard M1 := by
    have hsub : subsetMask (1 <<< z2) M1 = true := by
      rw [subsetMask_iff]; intro w hw; rw [memBit_one_shiftLeft] at hw
      have : w = z2 := by simpa using hw
      subst this; exact hb21
    have hs := maskCard_sdiff hsub
    rw [maskCard_one_shiftLeft] at hs; exact hs
  have hpack_bound : H_coll.length + Aplus_clean.length + 1 ≤ maskCard M1 := by
    have hlen : L_disj.length = H_coll.length + Aplus_clean.length := by
      dsimp only [L_disj]; rw [List.length_append, List.length_map, List.length_map]
    omega
  -- Bound 2: H_inj.length + 1 + Aplus_miss.length <= Hp01.length
  let Hp01_noTop := Hp01.filter (fun W => W != (Bmax ||| M1))
  have hHp01_top : (Hp01.filter (fun W => !(W != (Bmax ||| M1)))).length = 1 :=
    nodup_filter_singleton_len hHp01_nd (hphi_mem Bmax hBmax_mem) _
      (fun W _ hW => by simpa using hW) (by simp)
  have hsp01_a := length_filter_add_not Hp01 (fun W => W != (Bmax ||| M1))
  have hsp01_b := length_filter_add_not Hp01_noTop (fun W => sdiffMask M1 W == 0)
  let Hp01_full := Hp01_noTop.filter (fun W => sdiffMask M1 W == 0)
  let Hp01_miss := Hp01_noTop.filter (fun W => !(sdiffMask M1 W == 0))
  have hHinj_le : H_inj.length ≤ Hp01_full.length := by
    refine card_le_of_injOn (fun B => B ||| M1) (hHp00_nd.filter _) ?_ hH_inj_on
    intro B hB
    have hB' := List.mem_filter.mp hB
    have hs0 : sdiffMask M1 (B ||| M1) = 0 := mask_ext.mp fun w => by
      rw [memBit_sdiffMask, memBit_or, memBit_zero]; cases memBit w M1 <;> cases memBit w B <;> rfl
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hphi_mem B hB'.1, hB'.2⟩, beq_iff_eq.mpr hs0⟩
  let psi : Nat → Nat := fun A =>
    if !(subsetMask (sdiffMask M1 A) Bmax) then Bmax ||| A else (pickHit H_coll M1 A Bmax) ||| A
  have hpsi_spec : ∀ A ∈ Aplus_miss, psi A ∈ Hp01_miss ∧
      sdiffMask M1 (psi A) ≠ 0 ∧ subsetMask (sdiffMask M1 (psi A)) (sdiffMask M1 A) = true := by
    intro A hA
    have hA' := List.mem_filter.mp hA
    have hAp := hAplus_prop A hA'.1
    have hA_av := hAp.1; have hA_z2 := hAp.2.2.1
    have hA_G : A ∈ layerG F T P := (List.mem_filter.mp hA_av).1
    have hA_z1 : memBit z1 A = false := by simpa using (List.mem_filter.mp hA_av).2
    have hsub_mono : ∀ B, subsetMask (sdiffMask M1 (B ||| A)) (sdiffMask M1 A) = true := fun B => by
      rw [subsetMask_iff]; intro w hw
      rw [memBit_sdiffMask, memBit_or] at hw
      have hw1 := (Bool.and_eq_true _ _).mp hw
      have hna : memBit w A = false := by
        cases hwa : memBit w A with
        | false => rfl
        | true => rw [hwa, Bool.or_true] at hw1; simp at hw1
      rw [memBit_sdiffMask, hw1.1, hna]; rfl
    have hmem_Hp01 : ∀ B ∈ Hp00, (B ||| A) ∈ Hp01 := fun B hB => by
      have hB1 := List.mem_filter.mp hB
      have hB2 := List.mem_filter.mp hB1.1
      have hBz1 : memBit z1 B = false := by
        simpa using ((Bool.and_eq_true _ _).mp hB1.2).1
      have hBA_H : (B ||| A) ∈ layerH F T P p := by
        rw [Nat.or_comm]; exact hGH A hA_G B hB2.1
      have hBA_z1 : memBit z1 (B ||| A) = false := by rw [memBit_or, hBz1, hA_z1]; rfl
      have hBA_z2 : memBit z2 (B ||| A) = true := by rw [memBit_or, hA_z2, Bool.or_true]
      have hneT : (B ||| A) ≠ T := fun heq => by rw [heq, hz1T] at hBA_z1; cases hBA_z1
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hBA_H, bne_iff_ne.mpr hneT⟩,
        by simp [hBA_z1, hBA_z2]⟩
    have hfin : ∀ B ∈ Hp00, sdiffMask M1 (B ||| A) ≠ 0 →
        (B ||| A) ∈ Hp01_miss ∧ sdiffMask M1 (B ||| A) ≠ 0 ∧ subsetMask (sdiffMask M1 (B ||| A)) (sdiffMask M1 A) = true := by
      intro B hB hne0
      have hneTop : (B ||| A) ≠ (Bmax ||| M1) := fun heq => hne0 <| mask_ext.mp fun w => by
        rw [memBit_sdiffMask, heq, memBit_or, memBit_zero]
        cases memBit w M1 <;> cases memBit w Bmax <;> rfl
      exact ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hmem_Hp01 B hB, bne_iff_ne.mpr hneTop⟩,
        by simp [hne0]⟩, hne0, hsub_mono B⟩
    by_cases hsubB : (!(subsetMask (sdiffMask M1 A) Bmax)) = true
    · simp only [psi, hsubB]
      have hnot : ¬ (∀ w, memBit w (sdiffMask M1 A) = true → memBit w Bmax = true) := by
        intro h; have := subsetMask_iff.mpr h; rw [this] at hsubB; simp at hsubB
      have hex : ∃ u, memBit u (sdiffMask M1 A) = true ∧ memBit u Bmax = false :=
        Classical.byContradiction fun hno => hnot fun w hw =>
          Classical.byContradiction fun hnb => hno ⟨w, hw, Bool.eq_false_iff.mpr hnb⟩
      obtain ⟨u, huMA, huBmax⟩ := hex
      rw [memBit_sdiffMask] at huMA
      have huMA' := (Bool.and_eq_true _ _).mp huMA
      have hne0 : sdiffMask M1 (Bmax ||| A) ≠ 0 := fun heq => by
        have h1 := congrArg (memBit u) heq
        have huA : memBit u A = false := by simpa using huMA'.2
        rw [memBit_sdiffMask, memBit_or, memBit_zero, huMA'.1, huBmax, huA] at h1; simp at h1
      exact hfin Bmax hBmax_mem hne0
    · have hf : (!(subsetMask (sdiffMask M1 A) Bmax)) = false := Bool.eq_false_iff.mpr hsubB
      have hany : H_coll.any (fun B => (sdiffMask M1 A &&& sdiffMask Bmax B) != 0) = true := by
        have hm := hA'.2; dsimp only [isMiss] at hm; rw [hf, Bool.false_or] at hm; exact hm
      let B0 := pickHit H_coll M1 A Bmax
      have hB0_spec := pickHit_spec H_coll M1 A Bmax hany
      have hB0_coll : B0 ∈ H_coll := hB0_spec.1
      have hB0_ne : (sdiffMask M1 A &&& sdiffMask Bmax B0) ≠ 0 := hB0_spec.2
      simp only [psi, hf]
      obtain ⟨u, hu⟩ := exists_memBit_of_ne_zero hB0_ne
      rw [memBit_and, memBit_sdiffMask, memBit_sdiffMask] at hu
      have hu1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hu).1
      have hu2 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hu).2
      have hne0 : sdiffMask M1 (B0 ||| A) ≠ 0 := fun heq => by
        have h1 := congrArg (memBit u) heq
        have huA : memBit u A = false := by simpa using hu1.2
        have huB : memBit u B0 = false := by simpa using hu2.2
        rw [memBit_sdiffMask, memBit_or, memBit_zero, hu1.1, huA, huB] at h1; simp at h1
      exact hfin B0 (List.mem_filter.mp hB0_coll).1 hne0
  have hmiss_le : Aplus_miss.length ≤ Hp01_miss.length := by
    refine card_le_of_injOn psi (hAplus_nd.filter _) (fun A hA => (hpsi_spec A hA).1) ?_
    intro A1 hA1 A2 hA2 heq
    exact Classical.byContradiction fun hne12 => by
      obtain ⟨_, hne0, hsub1⟩ := hpsi_spec A1 hA1
      obtain ⟨_, _, hsub2⟩ := hpsi_spec A2 hA2
      obtain ⟨u, hu⟩ := exists_memBit_of_ne_zero hne0
      have hu1 := subsetMask_iff.mp hsub1 u hu
      have hu2 := subsetMask_iff.mp hsub2 u (heq ▸ hu)
      have h0 := hAplus_disj A1 (List.mem_filter.mp hA1).1 A2 (List.mem_filter.mp hA2).1 hne12
      have h1 := congrArg (memBit u) h0
      rw [memBit_and, memBit_zero, hu1, hu2] at h1; cases h1
  have hspA' : Aplus_miss.length + Aplus_clean.length = Aplus.length := hspA
  have hsp01_a' : Hp01_noTop.length + (Hp01.filter (fun W => !(W != (Bmax ||| M1)))).length = Hp01.length := hsp01_a
  have hsp01_b' : Hp01_full.length + Hp01_miss.length = Hp01_noTop.length := hsp01_b
  simp only [Int.ofNat_eq_natCast]
  omega

end FranklHeight5
