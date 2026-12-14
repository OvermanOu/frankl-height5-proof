import FranklHeight5.Pillar4Orbit
import FranklHeight5.Pillar4

/-!
# Pillar 4 Row Soundness (`Pillar4Rows.lean`)

Unconditionally proves that every block of inequalities in `buildShardRows n mode`
(as well as `prod35` for `K = 3`) is satisfied by any `w : CanonicalP4Witness`.
-/

namespace FranklHeight5

/-! ## Venn Indicator Definitions for `c2` -/

def inFiberC2 (w : CanonicalP4Witness) (p : Nat) (e : Nat × Nat) : Bool :=
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  (barFamily R (fiberTrace w.F' K p)).any (fun D => (D != 0) && memBit e.1 D && memBit e.2 D)

def vennIdx (w : CanonicalP4Witness) (e : Nat × Nat) : Nat :=
  (if inFiberC2 w 1 e then 1 else 0) +
  (if inFiberC2 w 2 e then 2 else 0) +
  (if inFiberC2 w 4 e then 4 else 0)

def vennBucket (w : CanonicalP4Witness) (idx : Nat) : Nat :=
  let R := sdiffMask (unionAll w.F') (critMask w.F' w.t)
  ((pairsOf (maskElems R)).filter (fun e => vennIdx w e == idx)).length

/-! ## Private Helpers: Bitmasks, Lists, Sums, and Join-Irreducibles -/

private theorem memBit_two_pow_sub_one_local (m j : Nat) :
    memBit j ((1 <<< m) - 1) = decide (j < m) := by
  induction m generalizing j with
  | zero => simp [memBit_zero]
  | succ k ih =>
    have hpow : 1 <<< k ≥ 1 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
    have hsub : (1 <<< (k + 1)) - 1 = 2 * ((1 <<< k) - 1) + 1 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]; omega
    rw [hsub]
    cases j with
    | zero => simp [memBit, Nat.testBit_zero]
    | succ j' =>
      have hsucc : Nat.testBit (2 * ((1 <<< k) - 1) + 1) (j' + 1) =
          Nat.testBit ((1 <<< k) - 1) j' := by
        rw [Nat.testBit_succ]; congr 1; omega
      change Nat.testBit (2 * ((1 <<< k) - 1) + 1) (j' + 1) = decide (j' + 1 < k + 1)
      rw [hsucc]
      change memBit j' ((1 <<< k) - 1) = decide (j' + 1 < k + 1)
      rw [ih j']
      by_cases h : j' < k <;> simp [h, Nat.succ_lt_succ_iff]

private theorem maskCard_two_pow_sub_one (m : Nat) :
    maskCard ((1 <<< m) - 1) = m := by
  unfold maskCard
  have heq := nodup_length_eq_of_iff (maskElems_nodup ((1 <<< m) - 1)) List.nodup_range (fun x => by
    rw [mem_maskElems, memBit_two_pow_sub_one_local, decide_eq_true_eq, List.mem_range])
  simpa using heq

private theorem pop4_eq_maskCard_lt16 {p : Nat} (hp : p < 16) :
    maskCard p = pop4 p := by
  have hall : (List.range 16).all (fun q => maskCard q == pop4 q) = true := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp))

private theorem sdiff_15_card {p : Nat} (hp : p < 16) :
    maskCard (sdiffMask 15 p) = 4 - pop4 p := by
  have hall : (List.range 16).all (fun q => maskCard (sdiffMask 15 q) == 4 - pop4 q) = true := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp))

private theorem sdiff_7_card {p : Nat} (hp : p < 8) :
    maskCard (sdiffMask 7 p) = 3 - pop4 p := by
  have hall : (List.range 8).all (fun q => maskCard (sdiffMask 7 q) == 3 - pop4 q) = true := by decide
  exact beq_iff_eq.mp ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp))

private theorem subsetMask_15_lt16 {p : Nat} (hp : p < 16) : subsetMask p 15 = true := by
  have hall : (List.range 16).all (fun q => subsetMask q 15) = true := by decide
  exact (List.all_eq_true.mp hall) p (List.mem_range.mpr hp)

private theorem subsetMask_7_lt8 {p : Nat} (hp : p < 8) : subsetMask p 7 = true := by
  have hall : (List.range 8).all (fun q => subsetMask q 7) = true := by decide
  exact (List.all_eq_true.mp hall) p (List.mem_range.mpr hp)

private theorem length_filter_le_local {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

private theorem sum_if_filter_local {α : Type} (L : List α) (p : α → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp <;> omega

private theorem sum_filter_add_not_local (L : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

private theorem nodup_filter_eq_singleton_local {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {a : α} (ha : a ∈ L) (p : α → Bool) (hp : ∀ y, p y = true ↔ y = a) :
    L.filter p = [a] := by
  have hmem : a ∈ L.filter p := List.mem_filter.mpr ⟨ha, (hp a).mpr rfl⟩
  have hndf := hnd.filter p
  match hL : L.filter p with
  | [] => rw [hL] at hmem; cases hmem
  | [x] =>
    have hx : x = a := (hp x).mp (List.mem_filter.mp (by rw [hL]; simp)).2
    subst hx; rfl
  | x :: y :: _ =>
    exfalso
    have hx := (hp x).mp (List.mem_filter.mp (by rw [hL]; simp)).2
    have hy := (hp y).mp (List.mem_filter.mp (by rw [hL]; simp)).2
    rw [hL] at hndf
    exact (List.nodup_cons.mp hndf).1 (by rw [hx, hy]; simp)

private theorem sum_range_filter_fiber_eq {α : Type} (L : List α) (m : Nat)
    (f : α → Nat) (Q : Nat → Bool) (hlt : ∀ a ∈ L, f a < m) :
    (((List.range m).filter Q).map (fun p => (L.filter (fun a => f a == p)).length)).sum =
    (L.filter (fun a => Q (f a))).length := by
  induction L with
  | nil =>
    suffices ∀ R : List Nat, (R.map (fun _ => 0)).sum = 0 by simp [this]
    intro R; induction R with | nil => rfl | cons _ _ ih => simp [ih]
  | cons a t ih =>
    have ha_lt := hlt a (by simp)
    have ht_lt : ∀ b ∈ t, f b < m := fun b hb => hlt b (by simp [hb])
    have hrec := ih ht_lt
    have hsplit : ∀ R : List Nat,
        (R.map (fun p => ((a :: t).filter (fun x => f x == p)).length)).sum =
        (R.map (fun p => if f a == p then 1 else 0)).sum +
        (R.map (fun p => (t.filter (fun x => f x == p)).length)).sum := by
      intro R
      induction R with
      | nil => simp
      | cons r rs ihR =>
        have hcons : ((a :: t).filter (fun x => f x == r)).length =
            (if f a == r then 1 else 0) + (t.filter (fun x => f x == r)).length := by
          rw [List.filter_cons]
          cases hfa : (f a == r)
          · simp
          · simp [Nat.add_comm]
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          hcons, ihR]
        omega
    rw [hsplit _, hrec]
    rw [sum_if_filter_local]
    have hfil : ((List.range m).filter Q).filter (fun p => f a == p) =
        if Q (f a) then [f a] else [] := by
      by_cases hQ : Q (f a) = true
      · have htrue : (if Q (f a) then [f a] else []) = [f a] := by rw [hQ]; rfl
        rw [htrue]
        apply nodup_filter_eq_singleton_local (List.nodup_range.filter _)
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr ha_lt, hQ⟩
        · intro y; rw [beq_iff_eq, eq_comm]
      · have hQf : Q (f a) = false := by cases h : Q (f a) <;> simp_all
        have hfalse : (if Q (f a) then [f a] else []) = [] := by rw [hQf]; rfl
        rw [hfalse]
        suffices ∀ R : List Nat, (∀ p ∈ R, Q p = true) →
            R.filter (fun p => f a == p) = [] from
          this ((List.range m).filter Q) (fun p hp => (List.mem_filter.mp hp).2)
        intro R hR
        induction R with
        | nil => rfl
        | cons r rs ihR =>
          have hrQ := hR r (by simp)
          have hne : (f a == r) = false := by
            cases hb : (f a == r) with
            | false => rfl
            | true => rw [beq_iff_eq.mp hb] at hQf; rw [hrQ] at hQf; cases hQf
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          exact ihR (fun x hx => hR x (by simp [hx]))
    rw [hfil, List.filter_cons]
    cases hQ : Q (f a) <;> simp <;> omega

private theorem list_sum_map_le_nat {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem list_sum_map_add_nat {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_map_const_nat {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem list_sum_map_mul_nat {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem bits_ge1_local {m : Nat} (h : maskCard m ≥ 1) : ∃ x, memBit x m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | x :: _ => exact ⟨x, mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem exists_ji_hitting_sub {F : Family} {A : Nat} (hAF : A ∈ F)
    {x : Nat} (hxA : memBit x A = true) :
    ∃ J, J ∈ F ∧ isJI F J = true ∧ subsetMask J A = true ∧ memBit x J = true := by
  have hdecomp := lem_ji_decomp (maskCard A) A hAF (Nat.le_refl _)
  rw [hdecomp, memBit_unionAll, List.any_eq_true] at hxA
  rcases hxA with ⟨J, hJ_mem, hxJ⟩
  have hJ' := List.mem_filter.mp hJ_mem
  have hJp := (Bool.and_eq_true _ _).mp hJ'.2
  exact ⟨J, hJ'.1, hJp.1, hJp.2, hxJ⟩

private theorem critMask_sub_unionAll (F : Family) (t : Nat) :
    subsetMask (critMask F t) (unionAll F) = true :=
  subsetMask_iff.mpr fun x hx => ((memBit_critMask_iff F t x).mp hx).1

private theorem p4_K_card (w : CanonicalP4Witness) :
    maskCard (critMask w.F' w.t) = (match w.mode with | .K_eq_3 => 3 | _ => 4) := by
  rw [w.hK', maskCard_two_pow_sub_one]; rfl

private theorem p4_R_card (w : CanonicalP4Witness) :
    maskCard (sdiffMask (unionAll w.F') (critMask w.F' w.t)) =
    w.n - (match w.mode with | .K_eq_3 => 3 | _ => 4) := by
  have hKU := critMask_sub_unionAll w.F' w.t
  have hms := maskCard_sdiff hKU
  have hU_card : maskCard (unionAll w.F') = w.n := by rw [w.hU', maskCard_two_pow_sub_one]
  have hK_card := p4_K_card w
  rw [hU_card, hK_card] at hms
  omega

private theorem p4_r_bounds (w : CanonicalP4Witness) :
    let r := w.n - (match w.mode with | .K_eq_3 => 3 | _ => 4)
    1 ≤ r ∧ r ≤ 23 ∧ (w.mode = .K_eq_3 → 2 ≤ r) := by
  rcases w.hbounds with ⟨hm, hn5, hn26⟩ | ⟨hm, hn5, hn27⟩ | ⟨hm, hn5, hn27⟩ <;>
    simp [hm] <;> omega

private theorem p4_A_lt (w : CanonicalP4Witness) :
    ∀ A ∈ w.F', (A &&& critMask w.F' w.t) < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4) := by
  intro A _
  have h1 : (A &&& critMask w.F' w.t) ≤ critMask w.F' w.t := Nat.and_le_right
  rw [w.hK'] at h1 ⊢
  cases hm : w.mode
  · simp only [hm] at h1 ⊢; exact @Nat.lt_of_le_of_lt _ ((1 <<< 3) - 1) (1 <<< 3) h1 (by decide)
  · simp only [hm] at h1 ⊢; exact @Nat.lt_of_le_of_lt _ ((1 <<< 4) - 1) (1 <<< 4) h1 (by decide)
  · simp only [hm] at h1 ⊢; exact @Nat.lt_of_le_of_lt _ ((1 <<< 4) - 1) (1 <<< 4) h1 (by decide)

private theorem memBit_crit_of_lt {w : CanonicalP4Witness} {j : Nat}
    (hj : j < match w.mode with | .K_eq_3 => 3 | _ => 4) :
    memBit j (critMask w.F' w.t) = true := by
  rw [w.hK', memBit_two_pow_sub_one_local, decide_eq_true_eq]
  exact hj

private theorem p_sub_K {w : CanonicalP4Witness} {p : Nat}
    (hp : p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) :
    subsetMask p (critMask w.F' w.t) = true := by
  rw [w.hK']
  cases hm : w.mode <;> simp only [hm] at hp ⊢
  · exact subsetMask_7_lt8 hp
  · exact subsetMask_15_lt16 hp
  · exact subsetMask_15_lt16 hp

private theorem fiber_ub_h3_of_bar {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH3 : HeightAtMost A 3) :
    A.length ≤ 1 + maskCard R + maskCard R * (maskCard R - 1) / 2 := by
  let A0 := A.filter (fun D => D == 0)
  let Anz := A.filter (fun D => D != 0)
  let A1 := Anz.filter (fun D => maskCard D == 1)
  let A2 := Anz.filter (fun D => !(maskCard D == 1))
  have hA0 : A0 = [0] := nodup_filter_eq_singleton_local hnd h0 _ (fun y => by simp)
  have hsp0 := length_filter_add_not A (fun D => D == 0)
  have hA0_len : (A.filter (fun D => D == 0)).length = 1 := by
    change A0.length = 1; rw [hA0, List.length_singleton]
  have hAnz_len : (A.filter (fun D => !(D == 0))).length = Anz.length := by
    congr 1
  rw [hA0_len, hAnz_len] at hsp0
  have hsp1 := length_filter_add_not Anz (fun D => maskCard D == 1)
  change A1.length + A2.length = Anz.length at hsp1
  have hA1_nd : A1.Nodup := (hnd.filter _).filter _
  have hA1_len : A1.length ≤ maskCard R := by
    apply pairwise_disjoint_masks_le A1 R hA1_nd
    · intro d hd h0d
      have h1 := beq_iff_eq.mp (List.mem_filter.mp hd).2
      rw [h0d, maskCard_zero] at h1; cases h1
    · intro d hd
      exact hsub d (List.mem_filter.mp (List.mem_filter.mp hd).1).1
    · intro a ha b hb hne
      have ha1 := beq_iff_eq.mp (List.mem_filter.mp ha).2
      have hb1 := beq_iff_eq.mp (List.mem_filter.mp hb).2
      exact Classical.byContradiction fun hne0 => by
        have hpos := maskCard_pos_iff.mpr hne0
        have ha_eq := eq_of_subset_of_maskCard_eq (subsetMask_and_left a b)
          (by have := maskCard_le_of_subset (subsetMask_and_left a b); omega)
        have hb_eq := eq_of_subset_of_maskCard_eq (subsetMask_and_right a b)
          (by have := maskCard_le_of_subset (subsetMask_and_right a b); omega)
        exact hne (ha_eq.symm.trans hb_eq)
  have hsum_nz : (Anz.map maskCard).sum = barSum A := by
    have hs := sum_filter_add_not_local A (fun D => D == 0) maskCard
    have hA0s : (A0.map maskCard).sum = 0 := by rw [hA0]; simp [maskCard_zero]
    change (A0.map maskCard).sum + (Anz.map maskCard).sum = barSum A at hs
    omega
  have hsum_12 : (A1.map maskCard).sum + (A2.map maskCard).sum = barSum A := by
    rw [← hsum_nz]
    exact sum_filter_add_not_local Anz (fun D => maskCard D == 1) maskCard
  have hsum_A1 : (A1.map maskCard).sum = A1.length := by
    have h1 := list_sum_map_const_nat A1 1
    have h2 : A1.map maskCard = A1.map (fun _ => 1) :=
      List.map_congr_left fun d hd => beq_iff_eq.mp (List.mem_filter.mp hd).2
    rw [h2]; omega
  have hsum_A2 : 2 * A2.length ≤ (A2.map maskCard).sum := by
    have h1 := list_sum_map_le_nat A2 (fun _ => 2) maskCard (fun d hd => by
      have hd' := List.mem_filter.mp hd
      have hdnz := bne_iff_ne.mp (List.mem_filter.mp hd'.1).2
      have hpos := maskCard_pos_iff.mpr hdnz
      have hne1 : maskCard d ≠ 1 := by simpa using hd'.2
      omega)
    rw [list_sum_map_const_nat] at h1; omega
  have hpriv := lem_private_pair_bound hnd h0 hic hsub hH3
  have hc2_le : c2Count A R ≤ maskCard R * (maskCard R - 1) / 2 := by
    unfold c2Count c2Pairs
    have hle := length_filter_le_local (pairsOf (maskElems R))
      (fun p => A.any (fun D => (D != 0) && memBit p.1 D && memBit p.2 D))
    have hlp := length_pairsOf (maskElems R)
    unfold maskCard
    omega
  omega

private theorem exists_ji_avoiding_hitting (w : CanonicalP4Witness) {u j : Nat}
    (huR : memBit u (sdiffMask (unionAll w.F') (critMask w.F' w.t)) = true)
    (hjK : memBit j (critMask w.F' w.t) = true) :
    ∃ J ∈ w.F', isJI w.F' J = true ∧ memBit u J = false ∧ memBit j J = true := by
  have ht9 := lem_min5_t_ge_9 w.hF' w.hlen'
  rw [memBit_sdiffMask, Bool.and_eq_true] at huR
  have huU := huR.1
  have huK : memBit u (critMask w.F' w.t) = false := by simpa using huR.2
  have ⟨hjU, hfj⟩ := (memBit_critMask_iff w.F' w.t j).mp hjK
  have hne : j ≠ u := fun h => by subst h; rw [hjK] at huK; cases huK
  have hj_max : memBit j (maxAvoid w.F' u) = true :=
    crit_mem_maxAvoid w.hF' w.hle' w.hlen' hjU huU hfj hne
  have hlenF := w.hlen'
  have hmax_mem : maxAvoid w.F' u ∈ w.F' :=
    maxAvoid_mem w.hF'.1.1.2.2.2 (by have := w.hle' u; omega)
  obtain ⟨J, hJF, hJji, hJsub, hjJ⟩ := exists_ji_hitting_sub hmax_mem hj_max
  have huJ : memBit u J = false := by
    cases h : memBit u J with
    | false => rfl
    | true =>
      have := memBit_of_subsetMask hJsub h
      rw [maxAvoid_avoid] at this; cases this
  exact ⟨J, hJF, hJji, huJ, hjJ⟩

private theorem inFiberC2_or (w : CanonicalP4Witness) (p q : Nat) {e : Nat × Nat}
    (hp : inFiberC2 w p e = true) (hq : inFiberC2 w q e = true) :
    inFiberC2 w (p ||| q) e = true := by
  unfold inFiberC2 at hp hq ⊢
  rw [List.any_eq_true] at hp hq ⊢
  rcases hp with ⟨D1, hD1_bar, hD1_p⟩
  rcases hq with ⟨D2, hD2_bar, hD2_p⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hD1_p hD2_p
  unfold barFamily at hD1_bar hD2_bar ⊢
  rw [List.mem_map] at hD1_bar hD2_bar
  rcases hD1_bar with ⟨X1, hX1_ft, rfl⟩
  rcases hD2_bar with ⟨X2, hX2_ft, rfl⟩
  unfold fiberTrace at hX1_ft hX2_ft
  rw [List.mem_map] at hX1_ft hX2_ft
  rcases hX1_ft with ⟨A1, hA1_fil, rfl⟩
  rcases hX2_ft with ⟨A2, hA2_fil, rfl⟩
  have hA1' := List.mem_filter.mp hA1_fil
  have hA2' := List.mem_filter.mp hA2_fil
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  have hAK1 := beq_iff_eq.mp hA1'.2
  have hAK2 := beq_iff_eq.mp hA2'.2
  have huc := w.hF'.1.1.2.2.2
  have hA12 : A1 ||| A2 ∈ w.F' := huc A1 hA1'.1 A2 hA2'.1
  have h12K : ((A1 ||| A2) &&& K) = (p ||| q) := by
    apply mask_ext.mp; intro z
    have hz1 := congrArg (memBit z) hAK1
    have hz2 := congrArg (memBit z) hAK2
    simp only [memBit_and, memBit_or] at hz1 hz2 ⊢
    rw [← hz1, ← hz2]; cases memBit z A1 <;> cases memBit z A2 <;> cases memBit z K <;> rfl
  let D12 := sdiffMask R (sdiffMask (A1 ||| A2) K)
  have hD12_mem : D12 ∈ barFamily R (fiberTrace w.F' K (p ||| q)) :=
    List.mem_map.mpr ⟨sdiffMask (A1 ||| A2) K,
      List.mem_map.mpr ⟨A1 ||| A2, List.mem_filter.mpr ⟨hA12, beq_iff_eq.mpr h12K⟩, rfl⟩, rfl⟩
  have hbit : ∀ z, memBit z D12 = (memBit z (sdiffMask R (sdiffMask A1 K)) &&
      memBit z (sdiffMask R (sdiffMask A2 K))) := fun z => by
    dsimp only [D12]
    simp only [memBit_sdiffMask, memBit_or]
    cases memBit z R <;> cases memBit z A1 <;> cases memBit z A2 <;> cases memBit z K <;> rfl
  have he1 : memBit e.1 D12 = true := by rw [hbit, hD1_p.1.2, hD2_p.1.2]; rfl
  have he2 : memBit e.2 D12 = true := by rw [hbit, hD1_p.2, hD2_p.2]; rfl
  have hne0 : D12 ≠ 0 := fun h0 => by rw [h0, memBit_zero] at he1; cases he1
  exact ⟨D12, List.mem_map.mpr ⟨sdiffMask (A1 ||| A2) K,
    List.mem_map.mpr ⟨A1 ||| A2, List.mem_filter.mpr ⟨hA12, beq_iff_eq.mpr h12K⟩, rfl⟩, rfl⟩,
    by simp [hne0, he1, he2]⟩

private theorem c2Count_eq_filter_inFiberC2 (w : CanonicalP4Witness) (p : Nat) :
    let R := sdiffMask (unionAll w.F') (critMask w.F' w.t)
    c2Count (barFamily R (fiberTrace w.F' (critMask w.F' w.t) p)) R =
    ((pairsOf (maskElems R)).filter (fun e => inFiberC2 w p e)).length := by
  rfl

private theorem c2Count_le_p2 (w : CanonicalP4Witness) (p : Nat) :
    let K := critMask w.F' w.t
    let R := sdiffMask (unionAll w.F') K
    c2Count (barFamily R (fiberTrace w.F' K p)) R ≤ maskCard R * (maskCard R - 1) / 2 := by
  dsimp only
  rw [c2Count_eq_filter_inFiberC2]
  have hle := length_filter_le_local
    (pairsOf (maskElems (sdiffMask (unionAll w.F') (critMask w.F' w.t))))
    (fun e => inFiberC2 w p e)
  have hlp := length_pairsOf (maskElems (sdiffMask (unionAll w.F') (critMask w.F' w.t)))
  unfold maskCard
  omega

private theorem fiber_no_zero_of_pop1 {F : Family} (hF : IsCounterexample 5 F)
    {K p : Nat} (hpop : maskCard p = 1) :
    0 ∉ fiberTrace F K p := by
  intro h0
  unfold fiberTrace at h0
  rw [List.mem_map] at h0
  rcases h0 with ⟨A, hA, hsd0⟩
  have hA' := List.mem_filter.mp hA
  have hAK := beq_iff_eq.mp hA'.2
  have hAe : A = p := by
    apply mask_ext.mp; intro z
    have h1 := congrArg (memBit z) hsd0
    have h2 := congrArg (memBit z) hAK
    simp only [memBit_sdiffMask, memBit_zero, memBit_and] at h1 h2
    cases hzA : memBit z A <;> cases hzK : memBit z K <;> cases hzp : memBit z p <;>
      simp [hzA, hzK, hzp] at h1 h2 ⊢
  have hge2 := no_singletons hF A hA'.1
  rw [hAe, hpop] at hge2
  omega

private theorem k3_p0_r2_le1 (w : CanonicalP4Witness) (hm : w.mode = .K_eq_3) (hr2 : w.n - 3 = 2) :
    (fiberTrace w.F' (critMask w.F' w.t) 0).length ≤ 1 := by
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  have hr_eq2 : maskCard R = 2 := by rw [p4_R_card w, hm, hr2]
  have hnd := fiberTrace_nodup w.hF'.1.1.1 K 0
  have hsub : ∀ X ∈ fiberTrace w.F' K 0, X = R := by
    intro X hX
    have hXR : subsetMask X R = true :=
      fiberTrace_subset_R rfl (fun A hA => subset_unionAll hA) hX
    unfold fiberTrace at hX
    rw [List.mem_map] at hX
    rcases hX with ⟨A, hA, rfl⟩
    have hA' := List.mem_filter.mp hA
    have hAK0 := beq_iff_eq.mp hA'.2
    have hsd_eq : sdiffMask A K = A := by
      apply mask_ext.mp; intro z
      have hz := congrArg (memBit z) hAK0
      rw [memBit_and, memBit_zero] at hz
      rw [memBit_sdiffMask]
      cases hza : memBit z A <;> cases hzk : memBit z K <;> simp [hza, hzk] at hz ⊢
    rw [hsd_eq] at hXR ⊢
    have hcard_ge2 := no_singletons w.hF'.1 A hA'.1
    have hcard_le2 : maskCard A ≤ 2 := by
      have := maskCard_le_of_subset hXR
      omega
    exact eq_of_subset_of_maskCard_eq hXR (by omega)
  match hL : fiberTrace w.F' K 0 with
  | [] => simp
  | [X] => simp
  | X :: Y :: _ =>
    exfalso
    have h1 := hsub X (by rw [hL]; simp)
    have h2 := hsub Y (by rw [hL]; simp)
    rw [hL] at hnd
    exact (List.nodup_cons.mp hnd).1 (by rw [h1, h2]; simp)

private theorem lowPts_mem_of_le (r z : Nat) (hz : z ≤ r + 1) :
    (Int.ofNat z, lowFiberUb r z) ∈ (List.range (r + 2)).map (fun z => (Int.ofNat z, lowFiberUb r z)) :=
  List.mem_map.mpr ⟨z, List.mem_range.mpr (by omega), rfl⟩

private theorem sigPts_mem_of_bounds (r z : Nat) (hz1 : 1 ≤ z) (hz_ub : z ≤ 1 + r + (r * (r - 1)) / 2) :
    (Int.ofNat z, sigmaH3IcUbFast r z) ∈
      (((List.range (1 + r + (r * (r - 1)) / 2)).map (fun i => i + 1)).map
        (fun z => (Int.ofNat z, sigmaH3IcUbFast r z))) :=
  List.mem_map.mpr ⟨z, List.mem_map.mpr ⟨z - 1, List.mem_range.mpr (by omega), by omega⟩, rfl⟩

private theorem topPts_mem_of_bounds (r z : Nat) (hz_lb : r + 1 ≤ z)
    (hz_ub : z ≤ 1 + r + (r * (r - 1)) / 2) :
    let ubH3 := 1 + r + (r * (r - 1)) / 2
    let topCount := if ubH3 ≥ r + 1 then ubH3 - r else 0
    (Int.ofNat z, sigmaTopFiberUbFast r z) ∈
      (((List.range topCount).map (fun i => r + 1 + i)).map
        (fun z => (Int.ofNat z, sigmaTopFiberUbFast r z))) := by
  dsimp only
  have hge : 1 + r + (r * (r - 1)) / 2 ≥ r + 1 := by omega
  simp only [hge, ↓reduceIte]
  exact List.mem_map.mpr ⟨z, List.mem_map.mpr ⟨z - (r + 1), List.mem_range.mpr (by omega), by omega⟩, rfl⟩

/-! ## Exported Block 1: `lem_p4_t_bounds` & `lem_p4_fiber_bounds` (`r0` + `r1`) -/

theorem lem_p4_fiber_bounds (w : CanonicalP4Witness) :
    let K := critMask w.F' w.t
    let sCrit := match w.mode with | .K_eq_3 => 3 | _ => 4
    let r := w.n - sCrit
    let p2 := (r * (r - 1)) / 2
    let ubH3 := 1 + r + p2
    let zf := fun p => (fiberTrace w.F' K p).length
    match w.mode with
    | .K_eq_3 =>
      zf 0 ≤ (if r == 2 then 1 else r + 1) ∧
      (∀ p, 1 ≤ p → p ≤ 6 → 1 ≤ zf p ∧ zf p ≤ ubH3) ∧
      (r + 1 ≤ zf 7 ∧ zf 7 ≤ ubH3)
    | _ =>
      zf 0 ≤ 1 ∧
      (∀ p, 1 ≤ p → p < 16 →
        (pop4 p = 1 → zf p ≤ r + 1) ∧
        ((pop4 p = 2 ∨ pop4 p = 3) → 1 ≤ zf p ∧ zf p ≤ ubH3) ∧
        (pop4 p = 4 → r + 1 ≤ zf p ∧ zf p ≤ ubH3)) := by
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  dsimp only
  let sCrit := match w.mode with | .K_eq_3 => 3 | _ => 4
  let numP := 1 <<< sCrit
  let r := w.n - sCrit
  have hR_card : maskCard R = r := by
    have h := p4_R_card w
    dsimp only [r, sCrit]
    exact h
  have hK_card : maskCard K = sCrit := p4_K_card w
  have hcodim_ub : ∀ p, p < numP → maskCard (sdiffMask K p) ≤ 2 →
      (fiberTrace w.F' K p).length ≤ 1 + r + r * (r - 1) / 2 := by
    intro p hp hcodim
    have hpK : subsetMask p K = true := p_sub_K hp
    have hK3 : maskCard K ≥ 3 := by
      have hc := hK_card; dsimp only [sCrit] at hc
      cases hm : w.mode <;> (rw [hm] at hc; dsimp only at hc; change maskCard K = _ at hc; omega)
    have hH3 := lem_fiber_h3_of_codim_le_2 w.hF' w.hlen' w.hle' rfl hK3 hpK hcodim
    let A := barFamily R (fiberTrace w.F' K p)
    have hnd := barFamily_nodup (fiberTrace_nodup w.hF'.1.1.1 K p)
      (fun X hX => fiberTrace_subset_R rfl (fun Y hY => subset_unionAll hY) hX)
    have hic := barFamily_intersectionClosed (R := R) (fiberTrace_unionClosed w.hF'.1.1.2.2.2 K p)
    have hsub : ∀ D ∈ A, subsetMask D R = true := fun D hD => barFamily_subset hD
    have hlen_eq : A.length = (fiberTrace w.F' K p).length := barFamily_length R _
    rw [← hlen_eq, ← hR_card]
    exact fiber_ub_h3_of_bar hnd hH3.1 hic hsub hH3.2
  have hlow_ub : ∀ p, p < numP → maskCard (sdiffMask K p) ≥ 3 →
      (fiberTrace w.F' K p).length ≤ r + 1 := by
    intro p hp hcodim
    have hpK : subsetMask p K = true := p_sub_K hp
    have hres := (lem_full_top_fiber_h2 w.hF' w.hlen' w.hle' (subsetMask_refl K) hpK hcodim).2.1
    change (fiberTrace w.F' K p).length ≤ maskCard R + 1 at hres
    rw [hR_card] at hres
    exact hres
  have hcoatom_lb : ∀ p, p < numP →
      1 ≤ maskCard (sdiffMask K p) → maskCard (sdiffMask K p) ≤ 2 →
      1 ≤ (fiberTrace w.F' K p).length := by
    intro p hp h1 h2
    have hpK : subsetMask p K = true := p_sub_K hp
    exact lem_full_top_coatom_mem w.hF' w.hlen' w.hle' (subsetMask_refl K) hpK h1 h2
  have htop_lb : r + 1 ≤ (fiberTrace w.F' K K).length := by
    have h := lem_full_top_top_lb w.hF' w.hlen' w.hle' (subsetMask_refl K)
    change maskCard R + 1 ≤ (fiberTrace w.F' K K).length at h
    rw [hR_card] at h
    exact h
  have hK4_branch : ∀ (hm : w.mode ≠ .K_eq_3),
      let K := critMask w.F' w.t
      let r := w.n - 4
      let p2 := (r * (r - 1)) / 2
      let ubH3 := 1 + r + p2
      let zf := fun p => (fiberTrace w.F' K p).length
      zf 0 ≤ 1 ∧
      (∀ p, 1 ≤ p → p < 16 →
        (pop4 p = 1 → zf p ≤ r + 1) ∧
        ((pop4 p = 2 ∨ pop4 p = 3) → 1 ≤ zf p ∧ zf p ≤ ubH3) ∧
        (pop4 p = 4 → r + 1 ≤ zf p ∧ zf p ≤ ubH3)) := by
    intro hm
    have hsCrit4 : sCrit = 4 := by dsimp only [sCrit]; cases hw : w.mode <;> simp_all
    have hnum16 : numP = 16 := by dsimp only [numP]; rw [hsCrit4]; rfl
    have hK15 : K = 15 := by dsimp only [K]; rw [w.hK']; cases hw : w.mode <;> simp_all <;> rfl
    have hr4 : r = w.n - 4 := by dsimp only [r]; rw [hsCrit4]
    refine ⟨?_, ?_⟩
    · have hK4 : maskCard K ≥ 4 := by rw [hK_card, hsCrit4]; omega
      exact lem_p2_n15d w.hF' w.hlen' w.hle' hK4
    · intro p hp1 hp16
      have hcd : maskCard (sdiffMask K p) = 4 - pop4 p := by rw [hK15]; exact sdiff_15_card hp16
      refine ⟨fun h1 => by rw [← hr4]; exact hlow_ub p (by rw [hnum16]; exact hp16) (by omega), ?_, ?_⟩
      · rintro (h2 | h3)
        · exact ⟨hcoatom_lb p (by rw [hnum16]; exact hp16) (by omega) (by omega),
                 by rw [← hr4]; exact hcodim_ub p (by rw [hnum16]; exact hp16) (by omega)⟩
        · exact ⟨hcoatom_lb p (by rw [hnum16]; exact hp16) (by omega) (by omega),
                 by rw [← hr4]; exact hcodim_ub p (by rw [hnum16]; exact hp16) (by omega)⟩
      · intro h4
        have hp15 : p = 15 := by
          have hall : (List.range 16).all (fun q => decide (pop4 q = 4 → q = 15)) = true := by decide
          exact of_decide_eq_true ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp16)) h4
        subst hp15
        have htop_15 : r + 1 ≤ (fiberTrace w.F' K 15).length := by
          have h := lem_full_top_top_lb w.hF' w.hlen' w.hle' (subsetMask_refl K)
          change maskCard R + 1 ≤ (fiberTrace w.F' K K).length at h
          rw [hR_card] at h
          have hK15' : K = 15 := hK15
          rw [← hK15']; exact h
        rw [hr4] at htop_15
        exact ⟨htop_15, by rw [← hr4]; exact hcodim_ub 15 (by rw [hnum16]; omega) (by rw [hK15]; decide)⟩
  cases hm : w.mode
  · have hsCrit3 : sCrit = 3 := by dsimp only [sCrit]; rw [hm]
    have hnum8 : numP = 8 := by dsimp only [numP]; rw [hsCrit3]; rfl
    have hK7 : K = 7 := by dsimp only [K]; rw [w.hK', hm]; rfl
    have hr3 : r = w.n - 3 := by dsimp only [r]; rw [hsCrit3]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hr2 : w.n - 3 = 2
      · rw [hr2]; simp; exact k3_p0_r2_le1 w hm hr2
      · have hbe : (w.n - 3 == 2) = false := by simp [beq_eq_false_iff_ne, hr2]
        rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← hr3]; exact hlow_ub 0 (by rw [hnum8]; omega) (by rw [hK7]; decide)
    · intro p hp1 hp6
      have hcd : maskCard (sdiffMask K p) = 3 - pop4 p := by rw [hK7]; exact sdiff_7_card (by omega)
      have hpop_ge1 : 1 ≤ pop4 p ∧ pop4 p ≤ 2 := by
        have hall : (List.range 6).all (fun i =>
            let q := i + 1; decide (1 ≤ pop4 q ∧ pop4 q ≤ 2)) = true := by decide
        have hh := (List.all_eq_true.mp hall) (p - 1) (List.mem_range.mpr (by omega))
        simpa [show p - 1 + 1 = p from by omega] using hh
      exact ⟨hcoatom_lb p (by rw [hnum8]; omega) (by omega) (by omega),
             by rw [← hr3]; exact hcodim_ub p (by rw [hnum8]; omega) (by omega)⟩
    · have htop_7 : r + 1 ≤ (fiberTrace w.F' K 7).length := by
        have h := lem_full_top_top_lb w.hF' w.hlen' w.hle' (subsetMask_refl K)
        change maskCard R + 1 ≤ (fiberTrace w.F' K K).length at h
        rw [hR_card] at h
        have hK7' : K = 7 := hK7
        rw [← hK7']; exact h
      rw [hr3] at htop_7
      exact ⟨htop_7, by rw [← hr3]; exact hcodim_ub 7 (by rw [hnum8]; omega) (by rw [hK7]; decide)⟩
  · exact hK4_branch (by rw [hm]; intro h; cases h)
  · exact hK4_branch (by rw [hm]; intro h; cases h)

/-! ## Exported Block 2: `lem_p4_balance` (`rBalSum`, `rBalBits`, `rAvoid`) -/

theorem lem_p4_balance (w : CanonicalP4Witness) :
    let sCrit := match w.mode with | .K_eq_3 => 3 | _ => 4
    let numP := 1 <<< sCrit
    let K := critMask w.F' w.t
    let R := sdiffMask (unionAll w.F') K
    let r := w.n - sCrit
    let zf := fun p => (fiberTrace w.F' K p).length
    let sig := fun p => avoidSum R (fiberTrace w.F' K p)
    ((List.range numP).map zf).sum = 2 * w.t ∧
    (∀ bit, bit < sCrit →
      (((List.range numP).filter (fun p => ((p >>> bit) &&& 1) == 1)).map zf).sum = w.t) ∧
    r * w.t ≤ ((List.range numP).map sig).sum := by
  dsimp only
  let sCrit := match w.mode with | .K_eq_3 => 3 | _ => 4
  let numP := 1 <<< sCrit
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  have hR_card : maskCard R = w.n - sCrit := p4_R_card w
  have hA_lt := p4_A_lt w
  refine ⟨?_, ?_, ?_⟩
  · have hsum := sum_range_filter_fiber_eq w.F' numP (fun A => A &&& K) (fun _ => true) hA_lt
    have hfil : (List.range numP).filter (fun _ => true) = List.range numP := by
      induction List.range numP with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hfil] at hsum
    have hcongr : (List.range numP).map (fun p => (fiberTrace w.F' K p).length) =
        (List.range numP).map (fun p => (w.F'.filter (fun A => (A &&& K) == p)).length) :=
      List.map_congr_left fun p _ => fiberTrace_length w.F' K p
    rw [hcongr, hsum]
    have hfilF : w.F'.filter (fun _ => true) = w.F' := by
      induction w.F' with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hfilF, w.hlen']
  · intro bit hbit
    have hbitK : memBit bit K = true := memBit_crit_of_lt hbit
    have hsum := sum_range_filter_fiber_eq w.F' numP (fun A => A &&& K)
      (fun p => ((p >>> bit) &&& 1) == 1) hA_lt
    have hcongr : ((List.range numP).filter (fun p => ((p >>> bit) &&& 1) == 1)).map
        (fun p => (fiberTrace w.F' K p).length) =
        ((List.range numP).filter (fun p => ((p >>> bit) &&& 1) == 1)).map
          (fun p => (w.F'.filter (fun A => (A &&& K) == p)).length) :=
      List.map_congr_left fun p _ => fiberTrace_length w.F' K p
    rw [hcongr, hsum]
    have heq_fil : w.F'.filter (fun A => (((A &&& K) >>> bit) &&& 1) == 1) =
        w.F'.filter (fun A => memBit bit A) := by
      apply List.filter_congr; intro A _
      have htest : ∀ m : Nat, (((m >>> bit) &&& 1) == 1) = m.testBit bit := fun m => by
        unfold Nat.testBit
        have h1 : (m >>> bit) &&& 1 = (m >>> bit) % 2 := Nat.and_one_is_mod (m >>> bit)
        have hlt : (m >>> bit) &&& 1 < 2 := by rw [h1]; exact Nat.mod_lt _ (by omega)
        cases h : ((m >>> bit) &&& 1) with
        | zero => rw [Nat.and_comm 1 (m >>> bit), h]; decide
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; rw [Nat.and_comm 1 (m >>> bit), h]; decide
      rw [htest (A &&& K)]
      change memBit bit (A &&& K) = memBit bit A
      rw [memBit_and, hbitK, Bool.and_true]
    rw [heq_fil]
    exact ((memBit_critMask_iff w.F' w.t bit).mp hbitK).2
  · rw [← hR_card]
    exact global_avoid_sum_lb sCrit w.t w.hlen' w.hle' (and_sdiffMask_right (unionAll w.F') K) hA_lt

theorem lem_p4_t_bounds (w : CanonicalP4Witness) :
    2 * w.n - 1 ≤ w.t ∧ Int.ofNat w.t ≤ exactFtTCeiling w.n w.mode := by
  have h1 : 2 * w.n - 1 ≤ w.t := by
    have h := prop_t_ge_2n_sub_1 w.hF' w.t w.hlen'
    rwa [w.hU', maskCard_two_pow_sub_one] at h
  refine ⟨h1, ?_⟩
  have hbal := (lem_p4_balance w).1
  have hfb := lem_p4_fiber_bounds w
  let sCrit := match w.mode with | .K_eq_3 => 3 | _ => 4
  let numP := 1 <<< sCrit
  let K := critMask w.F' w.t
  let r := w.n - sCrit
  let ubH3 := 1 + r + r * (r - 1) / 2
  let ub : Nat → Nat := fun p =>
    match w.mode with
    | .K_eq_3 => if p == 0 then r + 1 else ubH3
    | _ => if p == 0 then 1 else if pop4 p == 1 then r + 1 else ubH3
  have hle_sum : 2 * w.t ≤ ((List.range numP).map ub).sum := by
    rw [← hbal]
    apply list_sum_map_le_nat
    intro p hp
    rw [List.mem_range] at hp
    cases hm : w.mode
    · simp only [hm] at hfb
      have hp8 : p < 8 := by simpa [numP, sCrit, hm] using hp
      dsimp only [ub, ubH3, r, sCrit]; simp only [hm]
      by_cases hp0 : p = 0
      · subst hp0; simp; have := hfb.1; split at this <;> omega
      · by_cases hp7 : p = 7
        · subst hp7; simp; exact hfb.2.2.2
        · simp [hp0]; exact (hfb.2.1 p (by omega) (by omega)).2
    · simp only [hm] at hfb
      have hp16 : p < 16 := by simpa [numP, sCrit, hm] using hp
      dsimp only [ub, ubH3, r, sCrit]; simp only [hm]
      by_cases hp0 : p = 0
      · subst hp0; simp; exact hfb.1
      · have hpop_range : pop4 p = 1 ∨ pop4 p = 2 ∨ pop4 p = 3 ∨ pop4 p = 4 := by
          have hall : (List.range 16).all (fun q =>
            decide (q ≥ 1 → pop4 q = 1 ∨ pop4 q = 2 ∨ pop4 q = 3 ∨ pop4 q = 4)) = true := by decide
          exact of_decide_eq_true ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp16)) (by omega)
        have hp_fb := hfb.2 p (by omega) hp16
        simp [hp0]
        rcases hpop_range with h | h | h | h
        · simp [h]; exact hp_fb.1 h
        · simp [h]; exact (hp_fb.2.1 (Or.inl h)).2
        · simp [h]; exact (hp_fb.2.1 (Or.inr h)).2
        · simp [h]; exact (hp_fb.2.2 h).2
    · simp only [hm] at hfb
      have hp16 : p < 16 := by simpa [numP, sCrit, hm] using hp
      dsimp only [ub, ubH3, r, sCrit]; simp only [hm]
      by_cases hp0 : p = 0
      · subst hp0; simp; exact hfb.1
      · have hpop_range : pop4 p = 1 ∨ pop4 p = 2 ∨ pop4 p = 3 ∨ pop4 p = 4 := by
          have hall : (List.range 16).all (fun q =>
            decide (q ≥ 1 → pop4 q = 1 ∨ pop4 q = 2 ∨ pop4 q = 3 ∨ pop4 q = 4)) = true := by decide
          exact of_decide_eq_true ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp16)) (by omega)
        have hp_fb := hfb.2 p (by omega) hp16
        simp [hp0]
        rcases hpop_range with h | h | h | h
        · simp [h]; exact hp_fb.1 h
        · simp [h]; exact (hp_fb.2.1 (Or.inl h)).2
        · simp [h]; exact (hp_fb.2.1 (Or.inr h)).2
        · simp [h]; exact (hp_fb.2.2 h).2
  unfold exactFtTCeiling
  have hk3_sum : ∀ (a d : Nat),
      ((List.range 8).map (fun p => if p == 0 then a else d)).sum = a + 7 * d := by
    intro a d
    simp only [List.range_succ, List.range_zero, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, List.map_singleton, List.sum_singleton]
    simp; omega
  have hk4_sum : ∀ (a c d : Nat),
      ((List.range 16).map (fun p => if p == 0 then a else if pop4 p == 1 then c else d)).sum =
      a + 4 * c + 11 * d := by
    intro a c d
    have hpop : pop4 1 = 1 ∧ pop4 2 = 1 ∧ pop4 3 = 2 ∧ pop4 4 = 1 ∧ pop4 5 = 2 ∧
        pop4 6 = 2 ∧ pop4 7 = 3 ∧ pop4 8 = 1 ∧ pop4 9 = 2 ∧ pop4 10 = 2 ∧
        pop4 11 = 3 ∧ pop4 12 = 2 ∧ pop4 13 = 3 ∧ pop4 14 = 3 ∧ pop4 15 = 4 := by decide
    simp only [List.range_succ, List.range_zero, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, List.map_singleton, List.sum_singleton, hpop]
    simp; omega
  cases hm : w.mode
  · have hnum8 : numP = 8 := by dsimp only [numP, sCrit]; rw [hm]; rfl
    rw [hnum8] at hle_sum
    have hsum_eval : ((List.range 8).map ub).sum = (r + 1) + 7 * ubH3 := by
      dsimp only [ub]; rw [hm]; exact hk3_sum (r + 1) ubH3
    rw [hsum_eval] at hle_sum
    dsimp only [ubH3, r, sCrit] at hle_sum
    simp only [hm] at hle_sum ⊢
    exact Int.ofNat_le.mpr (by omega)
  · have hnum16 : numP = 16 := by dsimp only [numP, sCrit]; rw [hm]; rfl
    rw [hnum16] at hle_sum
    have hsum_eval : ((List.range 16).map ub).sum = 1 + 4 * (r + 1) + 11 * ubH3 := by
      dsimp only [ub]; rw [hm]; exact hk4_sum 1 (r + 1) ubH3
    rw [hsum_eval] at hle_sum
    dsimp only [ubH3, r, sCrit] at hle_sum
    simp only [hm] at hle_sum ⊢
    exact Int.ofNat_le.mpr (by omega)
  · have hnum16 : numP = 16 := by dsimp only [numP, sCrit]; rw [hm]; rfl
    rw [hnum16] at hle_sum
    have hsum_eval : ((List.range 16).map ub).sum = 1 + 4 * (r + 1) + 11 * ubH3 := by
      dsimp only [ub]; rw [hm]; exact hk4_sum 1 (r + 1) ubH3
    rw [hsum_eval] at hle_sum
    dsimp only [ubH3, r, sCrit] at hle_sum
    simp only [hm] at hle_sum ⊢
    exact Int.ofNat_le.mpr (by omega)

/-! ## Exported Block 3: `lem_p4_fiber_cuts` (`rFibers`) -/

private theorem popHull_len_ge2 (acc : List (Int × Int)) (p : Int × Int)
    (hne : acc ≠ []) : (popHull acc p).length ≥ 2 := by
  match acc with
  | [] => exact False.elim (hne rfl)
  | [p1] => simp [popHull]
  | p2 :: p1 :: rest =>
    unfold popHull
    split
    · exact popHull_len_ge2 (p1 :: rest) p (by simp)
    · simp

private theorem upperHullSegs_empty_imp_len_le1 (pts : List (Int × Int))
    (hem : (upperHullSegs pts).isEmpty = true) : pts.length ≤ 1 := by
  unfold upperHullSegs at hem
  by_cases hle : pts.length ≤ 1
  · exact hle
  · exfalso
    have hge2 : pts.length ≥ 2 := by omega
    match hpts : pts with
    | [] => simp at hge2
    | [_] => simp at hge2
    | a :: b :: rest =>
      have hfold_ge2 : ∀ (L : List (Int × Int)) (acc : List (Int × Int)),
          acc.length ≥ 2 → (L.foldl popHull acc).length ≥ 2 := by
        intro L
        induction L with
        | nil => intro acc ha; exact ha
        | cons x xs ih =>
          intro acc ha
          rw [List.foldl_cons]
          exact ih _ (popHull_len_ge2 acc x (fun h => by rw [h] at ha; simp at ha))
      have hacc1 : (popHull [a] b).length ≥ 2 := popHull_len_ge2 [a] b (by simp)
      have hlen_res : ((a :: b :: rest).foldl popHull []).length ≥ 2 := by
        rw [List.foldl_cons, List.foldl_cons]
        have h0 : popHull [] a = [a] := rfl
        rw [h0]
        exact hfold_ge2 rest (popHull [a] b) hacc1
      have hrev_len : ((a :: b :: rest).foldl popHull []).reverse.length ≥ 2 := by
        rw [List.length_reverse]; exact hlen_res
      simp only [hle, ↓reduceIte] at hem
      match hrev : ((a :: b :: rest).foldl popHull []).reverse with
      | [] => rw [hrev] at hrev_len; simp at hrev_len
      | [_] => rw [hrev] at hrev_len; simp at hrev_len
      | u :: v :: ws =>
        rw [hrev] at hem
        simp [zipPairs] at hem

theorem lem_p4_fiber_cuts (w : CanonicalP4Witness) :
    let sCrit := match w.mode with | .K_eq_3 => 3 | _ => 4
    let numP := 1 <<< sCrit
    let km := numP - 1
    let K := critMask w.F' w.t
    let R := sdiffMask (unionAll w.F') K
    let r := w.n - sCrit
    let p2 := (r * (r - 1)) / 2
    let ubH3 := 1 + r + p2
    let zf := fun p => (fiberTrace w.F' K p).length
    let sig := fun p => avoidSum R (fiberTrace w.F' K p)
    let c2 := fun p => c2Count (barFamily R (fiberTrace w.F' K p)) R
    let sigPts := ((List.range ubH3).map (fun i => i + 1)).map (fun z => (Int.ofNat z, sigmaH3IcUbFast r z))
    let topCount := if ubH3 ≥ r + 1 then ubH3 - r else 0
    let topPts := ((List.range topCount).map (fun i => r + 1 + i)).map (fun z => (Int.ofNat z, sigmaTopFiberUbFast r z))
    let lowPts := (List.range (r + 2)).map (fun z => (Int.ofNat z, lowFiberUb r z))
    (match w.mode with
    | .K_eq_3 =>
      (r = 2 → sig 0 = 0) ∧
      (r ≠ 2 → Int.ofNat (sig 0) ≤ Int.ofNat r * Int.ofNat (zf 0) ∧ sig 0 ≤ r)
    | _ =>
      Int.ofNat (sig 0) ≤ (if r ≥ 2 then Int.ofNat (r - 2) else 0) * Int.ofNat (zf 0)) ∧
    (∀ p, 1 ≤ p → p < numP →
      let pc := pop4 p
      if pc ≤ sCrit - 3 then
        Int.ofNat (sig p) ≤ lowFiberUb r (zf p) ∧
        (∀ seg ∈ upperHullSegs lowPts,
          (seg.2.1 - seg.1.1) * Int.ofNat (sig p) - (seg.2.2 - seg.1.2) * Int.ofNat (zf p) ≤
          (seg.2.1 - seg.1.1) * seg.1.2 - (seg.2.2 - seg.1.2) * seg.1.1)
      else
        let segs := if p == km then upperHullSegs topPts else upperHullSegs sigPts
        c2 p ≤ p2 ∧
        Int.ofNat (c2 p) - Int.ofNat p2 * Int.ofNat (zf p) ≤ -Int.ofNat p2 ∧
        Int.ofNat (sig p) - Int.ofNat (zf p) - Int.ofNat (c2 p) ≤ -1 ∧
        Int.ofNat (sig p) ≤ (if p == km then sigmaTopFiberUbFast r (zf p) else sigmaH3IcUbFast r (zf p)) ∧
        (segs.isEmpty = true →
          Int.ofNat (sig p) ≤ (if p == km then sigmaTopFiberUbFast r (r + 1) else sigmaH3IcUbFast r 1)) ∧
        (∀ seg ∈ segs,
          (seg.2.1 - seg.1.1) * Int.ofNat (sig p) - (seg.2.2 - seg.1.2) * Int.ofNat (zf p) ≤
          (seg.2.1 - seg.1.1) * seg.1.2 - (seg.2.2 - seg.1.2) * seg.1.1)) := by
  intro sCrit numP km K R r p2 ubH3 zf sig c2 sigPts topCount topPts lowPts
  have hR_card : maskCard R = r := p4_R_card w
  have hK_card : maskCard K = sCrit := p4_K_card w
  have hr_bnds := p4_r_bounds w
  have hr1 : 1 ≤ r := hr_bnds.1
  have hr23 : r ≤ 23 := hr_bnds.2.1
  have hfb := lem_p4_fiber_bounds w
  have hchk := (List.all_eq_true.mp all_hulls_r1_23_verified) (r - 1) (List.mem_range.mpr (by omega))
  dsimp only [checkHullForR] at hchk
  rw [show r - 1 + 1 = r from by omega] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hSigDom : secantDominatesAll _ (upperHullSegs _) = true := hchk.1.1
  have hTopDom : secantDominatesAll _ (upperHullSegs _) = true := hchk.1.2
  have hLowDom : secantDominatesAll _ (upperHullSegs _) = true := hchk.2
  have hk4_p0 : ∀ (hm_ne : w.mode ≠ .K_eq_3),
      Int.ofNat (avoidSum R (fiberTrace w.F' K 0)) ≤
        (if w.n - 4 ≥ 2 then Int.ofNat (w.n - 4 - 2) else 0) * Int.ofNat (fiberTrace w.F' K 0).length := by
    intro hm_ne
    have hz0_le1 : (fiberTrace w.F' K 0).length ≤ 1 := by
      cases hw : w.mode
      · exact False.elim (hm_ne hw)
      · simp only [hw] at hfb; exact hfb.1
      · simp only [hw] at hfb; exact hfb.1
    by_cases hz0 : (fiberTrace w.F' K 0).length = 0
    · have hem : fiberTrace w.F' K 0 = [] := List.eq_nil_of_length_eq_zero hz0
      rw [hem]; simp [avoidSum]
    · have hz1 : (fiberTrace w.F' K 0).length = 1 := by omega
      match hL : fiberTrace w.F' K 0 with
      | [] => rw [hL] at hz1; simp at hz1
      | [X] =>
        have hX_mem : X ∈ fiberTrace w.F' K 0 := by rw [hL]; simp
        have hXR : subsetMask X R = true :=
          fiberTrace_subset_R rfl (fun A hA => subset_unionAll hA) hX_mem
        have hX_orig : ∃ A ∈ w.F', (A &&& K) = 0 ∧ sdiffMask A K = X := by
          unfold fiberTrace at hX_mem; rw [List.mem_map] at hX_mem
          rcases hX_mem with ⟨A, hA, rfl⟩
          have hA' := List.mem_filter.mp hA
          exact ⟨A, hA'.1, beq_iff_eq.mp hA'.2, rfl⟩
        rcases hX_orig with ⟨A, hAF, hAK0, rfl⟩
        have hsd_eq : sdiffMask A K = A := by
          apply mask_ext.mp; intro z
          have hz := congrArg (memBit z) hAK0
          rw [memBit_and, memBit_zero] at hz
          rw [memBit_sdiffMask]
          cases hza : memBit z A <;> cases hzk : memBit z K <;> simp [hza, hzk] at hz ⊢
        rw [hsd_eq] at hXR ⊢
        have hA_ge2 := no_singletons w.hF'.1 A hAF
        have hR_ge2 : maskCard R ≥ 2 := Nat.le_trans hA_ge2 (maskCard_le_of_subset hXR)
        have hsd_card := maskCard_sdiff hXR
        have hR_eq : maskCard R = w.n - 4 := by
          have := hR_card; dsimp only [r, sCrit] at this
          cases hw : w.mode <;> simp [hw] at hm_ne this <;> exact this
        have hge2 : w.n - 4 ≥ 2 := by omega
        simp only [hge2, ↓reduceIte, List.length_singleton, avoidSum, List.map_singleton,
          List.sum_singleton]
        exact Int.ofNat_le.mpr (by omega)
      | _ :: _ :: _ => rw [hL] at hz1; simp at hz1
  refine ⟨?_, ?_⟩
  · cases hm : w.mode
    · have hK3 : maskCard K = 3 := by
        have := hK_card; dsimp only [sCrit] at this; rw [hm] at this; exact this
      have hk3 := lem_k3_p0_avoid_ub w.hF' w.hlen' w.hle' hK3
      have hr_eq : maskCard R = w.n - 3 := by
        have := hR_card; dsimp only [r, sCrit] at this; rw [hm] at this; exact this
      have hk3_0 := hk3.1; have hk3_1 := hk3.2.1; have hk3_2 := hk3.2.2
      dsimp only [r, sCrit, sig, zf, K, R] at hr_eq hk3_0 hk3_1 hk3_2 ⊢
      rw [hm]
      dsimp only
      rw [hr_eq] at hk3_1 hk3_2
      refine ⟨fun hr2 => ?_, fun hne2 => ?_⟩
      · by_cases hz0 : (fiberTrace w.F' (critMask w.F' w.t) 0).length = 0
        · exact hk3_0 hz0
        · by_cases hz1 : (fiberTrace w.F' (critMask w.F' w.t) 0).length = 1
          · have h1 := (hk3_1 hz1).2; omega
          · exfalso; have h2 := (hk3_2 (by omega)).1; omega
      · by_cases hz0 : (fiberTrace w.F' (critMask w.F' w.t) 0).length = 0
        · rw [hk3_0 hz0]; exact ⟨Int.ofNat_le.mpr (by omega), by omega⟩
        · by_cases hz1 : (fiberTrace w.F' (critMask w.F' w.t) 0).length = 1
          · have h1 := (hk3_1 hz1).2
            rw [hz1]
            exact ⟨Int.ofNat_le.mpr (by omega), by omega⟩
          · have h2 := (hk3_2 (by omega)).2.2
            have hz_ge2 : (fiberTrace w.F' (critMask w.F' w.t) 0).length ≥ 2 := by omega
            have hmul : (w.n - 3) ≤ (w.n - 3) * (fiberTrace w.F' (critMask w.F' w.t) 0).length :=
              Nat.le_mul_of_pos_right _ (by omega)
            exact ⟨Int.ofNat_le.mpr (by omega), h2⟩
    · dsimp only [r, sCrit, sig, zf]
      simp only [hm]
      exact hk4_p0 (fun h => P4Orbit.noConfusion (hm.symm.trans h))
    · dsimp only [r, sCrit, sig, zf]
      simp only [hm]
      exact hk4_p0 (fun h => P4Orbit.noConfusion (hm.symm.trans h))
  · intro p hp1 hp_lt
    change (if pop4 p ≤ sCrit - 3 then _ else _)
    have hpK : subsetMask p K = true := p_sub_K hp_lt
    by_cases hlow : pop4 p ≤ sCrit - 3
    · simp only [hlow, ↓reduceIte]
      have hsCrit4 : sCrit = 4 := by
        cases hm : w.mode
        · dsimp only [sCrit] at hlow ⊢; rw [hm] at hlow; dsimp only at hlow
          have hpop1 : pop4 p ≥ 1 := by
            have hall : (List.range 8).all (fun q => decide (1 ≤ q → 1 ≤ pop4 q)) = true := by decide
            have hp8 : p < 8 := by dsimp only [numP, sCrit] at hp_lt; rw [hm] at hp_lt; exact hp_lt
            exact of_decide_eq_true ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp8)) hp1
          omega
        · dsimp only [sCrit]; rw [hm]
        · dsimp only [sCrit]; rw [hm]
      have hp16 : p < 16 := by dsimp only [numP] at hp_lt; rw [hsCrit4] at hp_lt; exact hp_lt
      have hpop1 : pop4 p = 1 := by
        have hge1 : pop4 p ≥ 1 := by
          have hall : (List.range 16).all (fun q => decide (1 ≤ q → 1 ≤ pop4 q)) = true := by decide
          exact of_decide_eq_true ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp16)) hp1
        omega
      have hK15 : K = 15 := by
        dsimp only [K]; rw [w.hK']
        cases hm : w.mode <;> (dsimp only [sCrit] at hsCrit4; rw [hm] at hsCrit4; try cases hsCrit4) <;> rfl
      have hz_ub : (fiberTrace w.F' K p).length ≤ r + 1 := by
        have hcodim : maskCard (sdiffMask K p) ≥ 3 := by
          rw [hK15, sdiff_15_card hp16, hpop1]; omega
        have hres := (lem_full_top_fiber_h2 w.hF' w.hlen' w.hle' (subsetMask_refl K) hpK hcodim).2.1
        change (fiberTrace w.F' K p).length ≤ maskCard R + 1 at hres
        rw [hR_card] at hres; exact hres
      have hsig_le : Int.ofNat (avoidSum R (fiberTrace w.F' K p)) ≤
          lowFiberUb r (fiberTrace w.F' K p).length := by
        by_cases hz0 : (fiberTrace w.F' K p).length = 0
        · have hem : fiberTrace w.F' K p = [] := List.eq_nil_of_length_eq_zero hz0
          rw [hz0, hem]; simp [avoidSum, lowFiberUb]
        · have hne : fiberTrace w.F' K p ≠ [] := fun hem => hz0 (by rw [hem, List.length_nil])
          have hno0 : 0 ∉ fiberTrace w.F' K p :=
            fiber_no_zero_of_pop1 w.hF'.1 (by rw [pop4_eq_maskCard_lt16 hp16, hpop1])
          have hcodim : maskCard (sdiffMask K p) ≥ 3 := by
            rw [hK15, sdiff_15_card hp16, hpop1]; omega
          have hH2 := (lem_full_top_fiber_h2 w.hF' w.hlen' w.hle' (subsetMask_refl K) hpK hcodim).1
          have hsub : ∀ S ∈ fiberTrace w.F' K p, subsetMask S R = true :=
            fun S hS => fiberTrace_subset_R rfl (fun A hA => subset_unionAll hA) hS
          have hle := lem_h2_avoidance_free_low (fiberTrace_nodup w.hF'.1.1.1 K p)
            hne hno0 (fiberTrace_unionClosed w.hF'.1.1.2.2.2 K p) hH2 hsub
          rwa [hR_card] at hle
      refine ⟨hsig_le, fun seg hseg => ?_⟩
      exact secantDominatesAll_sound _ _ hLowDom (lowPts_mem_of_le r _ hz_ub) hsig_le hseg
    · change (if pop4 p ≤ sCrit - 3 then _ else _)
      simp only [hlow, ↓reduceIte]
      have hcodim : maskCard (sdiffMask K p) ≤ 2 := by
        cases hm : w.mode
        · have hp8 : p < 8 := by simpa [numP, sCrit, hm] using hp_lt
          have hK7 : K = 7 := by have := w.hK'; rw [hm] at this; exact this
          have hpop1 : 1 ≤ pop4 p := by
            have hall : (List.range 8).all (fun q => decide (1 ≤ q → 1 ≤ pop4 q)) = true := by decide
            exact of_decide_eq_true ((List.all_eq_true.mp hall) p (List.mem_range.mpr hp8)) hp1
          rw [hK7, sdiff_7_card hp8]; omega
        · have hp16 : p < 16 := by simpa [numP, sCrit, hm] using hp_lt
          have hK15 : K = 15 := by have := w.hK'; rw [hm] at this; exact this
          have hsCrit4 : sCrit = 4 := by dsimp only [sCrit]; rw [hm]
          rw [hsCrit4] at hlow
          rw [hK15, sdiff_15_card hp16]; omega
        · have hp16 : p < 16 := by simpa [numP, sCrit, hm] using hp_lt
          have hK15 : K = 15 := by have := w.hK'; rw [hm] at this; exact this
          have hsCrit4 : sCrit = 4 := by dsimp only [sCrit]; rw [hm]
          rw [hsCrit4] at hlow
          rw [hK15, sdiff_15_card hp16]; omega
      have hK3 : maskCard K ≥ 3 := by
        have hc := hK_card; dsimp only [sCrit] at hc
        cases hm : w.mode <;> (rw [hm] at hc; dsimp only at hc; change maskCard K = _ at hc; omega)
      have hH3 := lem_fiber_h3_of_codim_le_2 w.hF' w.hlen' w.hle' rfl hK3 hpK hcodim
      let A := barFamily R (fiberTrace w.F' K p)
      have hH3_0 : 0 ∈ A := hH3.1
      have hH3_h : HeightAtMost A 3 := hH3.2
      have hnd := barFamily_nodup (fiberTrace_nodup w.hF'.1.1.1 K p)
        (fun X hX => fiberTrace_subset_R rfl (fun Y hY => subset_unionAll hY) hX)
      have hic := barFamily_intersectionClosed (R := R) (fiberTrace_unionClosed w.hF'.1.1.2.2.2 K p)
      have hsub : ∀ D ∈ A, subsetMask D R = true := fun D hD => barFamily_subset hD
      have hlen_eq : A.length = (fiberTrace w.F' K p).length := barFamily_length R _
      have hsig_bar : avoidSum R (fiberTrace w.F' K p) = barSum A := avoidSum_eq_barSum R _
      have hz_ge1 : 1 ≤ (fiberTrace w.F' K p).length := by
        by_cases hcd0 : maskCard (sdiffMask K p) = 0
        · have hpK_eq : p = K := by
            have hD0 : sdiffMask K p = 0 := Classical.byContradiction fun hne => by
              have := maskCard_pos_iff.mpr hne; omega
            have := or_sdiffMask_of_subset hpK
            rw [hD0] at this; simpa using this
          rw [hpK_eq]
          have htop := lem_full_top_top_lb w.hF' w.hlen' w.hle' (subsetMask_refl K)
          change maskCard R + 1 ≤ (fiberTrace w.F' K K).length at htop
          omega
        · exact lem_full_top_coatom_mem w.hF' w.hlen' w.hle' (subsetMask_refl K) hpK (by omega) hcodim
      have hz_ub : (fiberTrace w.F' K p).length ≤ ubH3 := by
        rw [← hlen_eq]; dsimp only [ubH3, p2]; rw [← hR_card]
        exact fiber_ub_h3_of_bar hnd hH3_0 hic hsub hH3_h
      have hc2_le : c2Count A R ≤ p2 := by
        dsimp only [p2]; rw [← hR_card]; exact c2Count_le_p2 w p
      have hc2_z : Int.ofNat (c2Count A R) - Int.ofNat p2 * Int.ofNat (fiberTrace w.F' K p).length ≤
          -Int.ofNat p2 := by
        by_cases hz1 : (fiberTrace w.F' K p).length = 1
        · have hA_eq0 : A = [0] := by
            have hA1 : A.length = 1 := by rw [hlen_eq, hz1]
            match hL : A with
            | [] => simp at hA1
            | [x] =>
              have hx0 : 0 ∈ [x] := hL ▸ hH3_0
              simp at hx0; subst hx0; rfl
            | _ :: _ :: _ => simp at hA1
          have hc2_0 : c2Count A R = 0 := by
            unfold c2Count c2Pairs; rw [hA_eq0]; simp
          rw [hc2_0, hz1]
          change (0 : Int) - Int.ofNat p2 * 1 ≤ -Int.ofNat p2
          rw [Int.mul_one, Int.zero_sub]
          exact Int.le_refl _
        · have hz2 : (fiberTrace w.F' K p).length ≥ 2 := by omega
          have hmul : 2 * p2 ≤ p2 * (fiberTrace w.F' K p).length := by
            calc 2 * p2 ≤ (fiberTrace w.F' K p).length * p2 := Nat.mul_le_mul_right p2 hz2
            _ = p2 * (fiberTrace w.F' K p).length := Nat.mul_comm _ _
          have hmul_int : Int.ofNat (p2 * (fiberTrace w.F' K p).length) =
              Int.ofNat p2 * Int.ofNat (fiberTrace w.F' K p).length := rfl
          have hc2_int : Int.ofNat (c2Count A R) ≤ Int.ofNat p2 := Int.ofNat_le.mpr hc2_le
          have hmul_int2 : Int.ofNat (2 * p2) ≤ Int.ofNat (p2 * (fiberTrace w.F' K p).length) :=
            Int.ofNat_le.mpr hmul
          have h2p : Int.ofNat (2 * p2) = 2 * Int.ofNat p2 := rfl
          omega
      have hpriv : Int.ofNat (avoidSum R (fiberTrace w.F' K p)) -
          Int.ofNat (fiberTrace w.F' K p).length - Int.ofNat (c2Count A R) ≤ -1 := by
        have h := lem_private_pair_bound hnd hH3_0 hic hsub hH3_h
        rw [hlen_eq, ← hsig_bar] at h
        obtain ⟨k, hk_len⟩ : ∃ k, (fiberTrace w.F' K p).length = k + 1 :=
          ⟨(fiberTrace w.F' K p).length - 1, by omega⟩
        rw [hk_len] at h ⊢
        have h' : Int.ofNat (avoidSum R (fiberTrace w.F' K p)) ≤
            Int.ofNat k + Int.ofNat (c2Count A R) := Int.ofNat_le.mpr h
        have hk1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        rw [hk1]
        omega
      have hkm_eq : km = K := by
        dsimp only [km, numP, K]; rw [w.hK']; rfl
      have htop_case : p = km →
          r + 1 ≤ (fiberTrace w.F' K p).length ∧
          Int.ofNat (avoidSum R (fiberTrace w.F' K p)) ≤
            sigmaTopFiberUbFast r (fiberTrace w.F' K p).length := by
        intro hpkm
        have hpK_eq : p = K := hpkm.trans hkm_eq
        subst hpK_eq
        have htop_lb : r + 1 ≤ (fiberTrace w.F' K K).length := by
          have h := lem_full_top_top_lb w.hF' w.hlen' w.hle' (subsetMask_refl K)
          change maskCard R + 1 ≤ (fiberTrace w.F' K K).length at h
          rw [hR_card] at h; exact h
        have hcbar := lem_maxAvoid_cbar_top w.hF' w.hlen' w.hle' (subsetMask_refl K)
        have h35b := prop_p3_n35b (fun u => sdiffMask R (sdiffMask (maxAvoid w.F' u) K))
          (by rw [hR_card]; exact hr1) hnd hH3_0 hic hsub hH3_h
          hcbar.2.1 hcbar.2.2.1 hcbar.2.2.2.1 hcbar.2.2.2.2
        have hfast := sigmaTopFiberUbFast_eq_sigmaTopFiberUb r (fiberTrace w.F' K K).length hr1 hr23 hz_ub
        have hle_top := h35b.2.2.2.2.2.2.2.2.2
        change Int.ofNat (barSum A) ≤ sigmaTopFiberUb (maskCard R) A.length at hle_top
        rw [hR_card, hlen_eq, ← hsig_bar, ← hfast] at hle_top
        exact ⟨htop_lb, hle_top⟩
      have hsig_case : p ≠ km →
          Int.ofNat (avoidSum R (fiberTrace w.F' K p)) ≤
            sigmaH3IcUbFast r (fiberTrace w.F' K p).length := by
        intro _
        have h35a := lem_p3_n35a_ic_ub hnd hH3_0 hic hsub hH3_h
        have hfast := sigmaH3IcUbFast_eq_sigmaH3IcUb r (fiberTrace w.F' K p).length hr1 hr23 hz_ub
        rw [hR_card, hlen_eq, ← hsig_bar, ← hfast] at h35a
        exact h35a
      have hsig_ub : Int.ofNat (avoidSum R (fiberTrace w.F' K p)) ≤
          if p == km then sigmaTopFiberUbFast r (fiberTrace w.F' K p).length
          else sigmaH3IcUbFast r (fiberTrace w.F' K p).length := by
        by_cases hpkm : p = km
        · simp only [beq_iff_eq.mpr hpkm, ↓reduceIte]; exact (htop_case hpkm).2
        · have hne : (p == km) = false := by simp [beq_eq_false_iff_ne, hpkm]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hsig_case hpkm
      refine ⟨hc2_le, hc2_z, hpriv, hsig_ub, ?_, ?_⟩
      · intro hem
        by_cases hpkm : p = km
        · have hbeq : (p == km) = true := beq_iff_eq.mpr hpkm
          simp only [hbeq, ↓reduceIte] at hem ⊢
          have hlen1 := upperHullSegs_empty_imp_len_le1 _ hem
          dsimp only [topPts] at hlen1
          have htopCount : (if ubH3 ≥ r + 1 then ubH3 - r else 0) ≤ 1 := by
            simpa [List.length_map, List.length_range] using hlen1
          have hge_ub : ubH3 ≥ r + 1 := by dsimp only [ubH3, p2]; omega
          simp only [hge_ub, ↓reduceIte] at htopCount
          have htop_lb := (htop_case hpkm).1
          have hz_eq : (fiberTrace w.F' K p).length = r + 1 := by omega
          have hsig := (htop_case hpkm).2
          rwa [hz_eq] at hsig
        · exfalso
          have hne : (p == km) = false := by simp [beq_eq_false_iff_ne, hpkm]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hem
          have hlen1 := upperHullSegs_empty_imp_len_le1 _ hem
          dsimp only [sigPts] at hlen1
          have hub_le1 : ubH3 ≤ 1 := by simpa [List.length_map, List.length_range] using hlen1
          dsimp only [ubH3] at hub_le1
          omega
      · intro seg hseg
        by_cases hpkm : p = km
        · have hbeq : (p == km) = true := beq_iff_eq.mpr hpkm
          simp only [hbeq, ↓reduceIte] at hseg
          exact secantDominatesAll_sound _ _ hTopDom
            (topPts_mem_of_bounds r _ (htop_case hpkm).1 hz_ub) (htop_case hpkm).2 hseg
        · have hne : (p == km) = false := by simp [beq_eq_false_iff_ne, hpkm]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hseg
          exact secantDominatesAll_sound _ _ hSigDom
            (sigPts_mem_of_bounds r _ hz_ge1 hz_ub) (hsig_case hpkm) hseg

/-! ## Exported Block 4: `lem_p4_k3_venn_and_prod35` (`rOrbit` for `.K_eq_3` + `prod35`) -/

private theorem and_or_distrib_right_mask (a b k : Nat) :
    ((a ||| b) &&& k) = ((a &&& k) ||| (b &&& k)) := by
  apply mask_ext.mp; intro z
  simp only [memBit_and, memBit_or]
  cases memBit z a <;> cases memBit z b <;> cases memBit z k <;> rfl

private theorem sdiff_or_distrib_mask (a b k : Nat) :
    sdiffMask (a ||| b) k = sdiffMask a k ||| sdiffMask b k := by
  apply mask_ext.mp; intro z
  simp only [memBit_sdiffMask, memBit_or]
  cases memBit z a <;> cases memBit z b <;> cases memBit z k <;> rfl

private theorem k3_ji_wt (w : CanonicalP4Witness) (hm : w.mode = .K_eq_3)
    {J : Nat} (hJ : isJI w.F' J = true) : maskCard (J &&& 7) ≤ 1 := by
  rcases w with ⟨_, mode, _, _, _, _, _, _, _, _, hJI_wt, _, _⟩
  dsimp only at hm
  subst hm
  exact hJI_wt J hJ

private theorem k3_inFiberC2_rev (w : CanonicalP4Witness) (hm : w.mode = .K_eq_3)
    {p b : Nat} (hb3 : b < 3) (hbp : memBit b p = true) {e : Nat × Nat}
    (hp : inFiberC2 w p e = true) :
    inFiberC2 w (1 <<< b) e = true := by
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  have hK7 : K = 7 := by dsimp only [K]; rw [w.hK', hm]; rfl
  unfold inFiberC2 at hp ⊢
  rw [List.any_eq_true] at hp ⊢
  rcases hp with ⟨D, hD_bar, hD_p⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hD_p
  unfold barFamily at hD_bar
  rw [List.mem_map] at hD_bar
  rcases hD_bar with ⟨X, hX_ft, rfl⟩
  unfold fiberTrace at hX_ft
  rw [List.mem_map] at hX_ft
  rcases hX_ft with ⟨A, hA_fil, rfl⟩
  have hA' := List.mem_filter.mp hA_fil
  have hAK := beq_iff_eq.mp hA'.2
  have hbA : memBit b A = true := by
    have h1 := congrArg (memBit b) hAK
    rw [memBit_and] at h1
    cases h : memBit b A <;> simp [h, hbp] at h1 ⊢
  obtain ⟨J, hJF, hJji, hJsub, hbJ⟩ := exists_ji_hitting_sub hA'.1 hbA
  have hJ_wt := k3_ji_wt w hm hJji
  have hb7 : memBit b 7 = true := by
    change Nat.testBit 7 b = true
    match b with | 0 => decide | 1 => decide | 2 => decide | _ + 3 => omega
  have hbJK : memBit b (J &&& 7) = true := by rw [memBit_and, hbJ, hb7]; rfl
  have hJK_card : maskCard (J &&& 7) = 1 := by
    have hge1 : 1 ≤ maskCard (J &&& 7) := maskCard_pos_iff.mpr fun h0 => by
      rw [h0, memBit_zero] at hbJK; cases hbJK
    omega
  have hJK_eq : J &&& 7 = 1 <<< b := by
    refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
      (by rw [maskCard_one_shiftLeft, hJK_card])).symm
    rw [memBit_one_shiftLeft] at hz
    have hzb : z = b := beq_iff_eq.mp hz
    subst hzb; exact hbJK
  let D' := sdiffMask R (sdiffMask J K)
  have hJK_eq' : J &&& K = 1 <<< b := by rw [hK7]; exact hJK_eq
  have hD'_bar : D' ∈ barFamily R (fiberTrace w.F' K (1 <<< b)) :=
    List.mem_map.mpr ⟨sdiffMask J K,
      List.mem_map.mpr ⟨J, List.mem_filter.mpr ⟨hJF, beq_iff_eq.mpr hJK_eq'⟩, rfl⟩, rfl⟩
  have hsubD : subsetMask (sdiffMask R (sdiffMask A K)) D' = true := by
    rw [subsetMask_iff]; intro z hz
    rw [memBit_sdiffMask, Bool.and_eq_true] at hz
    rw [memBit_sdiffMask, Bool.and_eq_true]
    refine ⟨hz.1, ?_⟩
    have hzAK : memBit z (sdiffMask A K) = false := by simpa using hz.2
    rw [memBit_sdiffMask] at hzAK ⊢
    cases hzJ : memBit z J with
    | false => simp
    | true =>
      have hzA := memBit_of_subsetMask hJsub hzJ
      rw [hzA, Bool.true_and] at hzAK
      simpa [hzJ] using hzAK
  have he1 := memBit_of_subsetMask hsubD hD_p.1.2
  have he2 := memBit_of_subsetMask hsubD hD_p.2
  have hne0 : D' ≠ 0 := fun h0 => by rw [h0, memBit_zero] at he1; cases he1
  exact ⟨D', hD'_bar, by simp [hne0, he1, he2]⟩

private theorem vennIdx_lt8 (w : CanonicalP4Witness) (e : Nat × Nat) : vennIdx w e < 8 := by
  unfold vennIdx
  cases inFiberC2 w 1 e <;> cases inFiberC2 w 2 e <;> cases inFiberC2 w 4 e <;> decide

private theorem vennIdx_bit_iff (w : CanonicalP4Witness) (e : Nat × Nat) :
    ((vennIdx w e &&& 1) != 0) = inFiberC2 w 1 e ∧
    ((vennIdx w e &&& 2) != 0) = inFiberC2 w 2 e ∧
    ((vennIdx w e &&& 4) != 0) = inFiberC2 w 4 e ∧
    ((vennIdx w e &&& 3) == 3) = (inFiberC2 w 1 e && inFiberC2 w 2 e) ∧
    ((vennIdx w e &&& 5) == 5) = (inFiberC2 w 1 e && inFiberC2 w 4 e) ∧
    ((vennIdx w e &&& 6) == 6) = (inFiberC2 w 2 e && inFiberC2 w 4 e) ∧
    (vennIdx w e == 7) = (inFiberC2 w 1 e && inFiberC2 w 2 e && inFiberC2 w 4 e) := by
  unfold vennIdx
  cases inFiberC2 w 1 e <;> cases inFiberC2 w 2 e <;> cases inFiberC2 w 4 e <;> decide

theorem lem_p4_k3_venn_and_prod35 (w : CanonicalP4Witness) (hm : w.mode = .K_eq_3) :
    let K := critMask w.F' w.t
    let R := sdiffMask (unionAll w.F') K
    let r := w.n - 3
    let p2 := (r * (r - 1)) / 2
    let zf := fun p => (fiberTrace w.F' K p).length
    let c2 := fun p => c2Count (barFamily R (fiberTrace w.F' K p)) R
    (∀ idx, idx < 8 → vennBucket w idx ≤ p2) ∧
    ((List.range 8).map (vennBucket w)).sum = p2 ∧
    (∀ p ∈ [1, 2, 4],
      c2 p = (((List.range 8).filter (fun idx => (idx &&& p) != 0)).map (vennBucket w)).sum) ∧
    (∀ p ∈ [3, 5, 6],
      c2 p = (((List.range 8).filter (fun idx => (idx &&& p) == p)).map (vennBucket w)).sum) ∧
    c2 7 = vennBucket w 7 ∧
    1 ≤ zf 3 ∧ 1 ≤ zf 5 ∧ r ≤ (zf 3 - 1) * (zf 5 - 1) := by
  dsimp only
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  let r := w.n - 3
  let p2 := (r * (r - 1)) / 2
  have hK7 : K = 7 := by dsimp only [K]; rw [w.hK', hm]; rfl
  have hR_card : maskCard R = r := by have := p4_R_card w; simp [hm] at this; exact this
  have hp2_eq : (pairsOf (maskElems R)).length = (w.n - 3) * (w.n - 3 - 1) / 2 := by
    have hlp := length_pairsOf (maskElems R)
    change 2 * (pairsOf (maskElems R)).length = maskCard R * (maskCard R - 1) at hlp
    rw [hR_card] at hlp
    dsimp only [r] at hlp; omega
  have hc2_char : ∀ p ∈ [1, 2, 3, 4, 5, 6, 7], ∀ Q : Nat → Bool,
      (∀ e, inFiberC2 w p e = Q (vennIdx w e)) →
      c2Count (barFamily R (fiberTrace w.F' K p)) R =
      (((List.range 8).filter Q).map (vennBucket w)).sum := by
    intro p _ Q hQ
    rw [c2Count_eq_filter_inFiberC2]
    have hsum := sum_range_filter_fiber_eq (pairsOf (maskElems R)) 8 (vennIdx w) Q
      (fun e _ => vennIdx_lt8 w e)
    have hcongr : ((List.range 8).filter Q).map (vennBucket w) =
        ((List.range 8).filter Q).map
          (fun idx => ((pairsOf (maskElems R)).filter (fun e => vennIdx w e == idx)).length) :=
      List.map_congr_left fun _ _ => rfl
    rw [hcongr, hsum]
    congr 1; exact List.filter_congr fun e _ => hQ e
  have hin3 : ∀ e, inFiberC2 w 3 e = (inFiberC2 w 1 e && inFiberC2 w 2 e) := fun e => by
    cases h : inFiberC2 w 3 e
    · cases h1 : inFiberC2 w 1 e <;> cases h2 : inFiberC2 w 2 e <;> try rfl
      have := inFiberC2_or w 1 2 h1 h2; change inFiberC2 w 3 e = true at this; rw [h] at this; cases this
    · have h1 := k3_inFiberC2_rev w hm (p := 3) (b := 0) (by decide) (by decide) h
      have h2 := k3_inFiberC2_rev w hm (p := 3) (b := 1) (by decide) (by decide) h
      change inFiberC2 w 1 e = true at h1; change inFiberC2 w 2 e = true at h2
      simp [h1, h2]
  have hin5 : ∀ e, inFiberC2 w 5 e = (inFiberC2 w 1 e && inFiberC2 w 4 e) := fun e => by
    cases h : inFiberC2 w 5 e
    · cases h1 : inFiberC2 w 1 e <;> cases h4 : inFiberC2 w 4 e <;> try rfl
      have := inFiberC2_or w 1 4 h1 h4; change inFiberC2 w 5 e = true at this; rw [h] at this; cases this
    · have h1 := k3_inFiberC2_rev w hm (p := 5) (b := 0) (by decide) (by decide) h
      have h4 := k3_inFiberC2_rev w hm (p := 5) (b := 2) (by decide) (by decide) h
      change inFiberC2 w 1 e = true at h1; change inFiberC2 w 4 e = true at h4
      simp [h1, h4]
  have hin6 : ∀ e, inFiberC2 w 6 e = (inFiberC2 w 2 e && inFiberC2 w 4 e) := fun e => by
    cases h : inFiberC2 w 6 e
    · cases h2 : inFiberC2 w 2 e <;> cases h4 : inFiberC2 w 4 e <;> try rfl
      have := inFiberC2_or w 2 4 h2 h4; change inFiberC2 w 6 e = true at this; rw [h] at this; cases this
    · have h2 := k3_inFiberC2_rev w hm (p := 6) (b := 1) (by decide) (by decide) h
      have h4 := k3_inFiberC2_rev w hm (p := 6) (b := 2) (by decide) (by decide) h
      change inFiberC2 w 2 e = true at h2; change inFiberC2 w 4 e = true at h4
      simp [h2, h4]
  have hin7 : ∀ e, inFiberC2 w 7 e = (inFiberC2 w 1 e && inFiberC2 w 2 e && inFiberC2 w 4 e) := fun e => by
    cases h : inFiberC2 w 7 e
    · cases h1 : inFiberC2 w 1 e <;> cases h2 : inFiberC2 w 2 e <;> cases h4 : inFiberC2 w 4 e <;> try rfl
      have h12 := inFiberC2_or w 1 2 h1 h2
      have h124 := inFiberC2_or w (1 ||| 2) 4 h12 h4
      change inFiberC2 w 7 e = true at h124; rw [h] at h124; cases h124
    · have h1 := k3_inFiberC2_rev w hm (p := 7) (b := 0) (by decide) (by decide) h
      have h2 := k3_inFiberC2_rev w hm (p := 7) (b := 1) (by decide) (by decide) h
      have h4 := k3_inFiberC2_rev w hm (p := 7) (b := 2) (by decide) (by decide) h
      change inFiberC2 w 1 e = true at h1; change inFiberC2 w 2 e = true at h2; change inFiberC2 w 4 e = true at h4
      simp [h1, h2, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx _
    unfold vennBucket
    rw [← hp2_eq]
    exact length_filter_le_local _ _
  · have hsum := sum_range_filter_fiber_eq (pairsOf (maskElems R)) 8 (vennIdx w) (fun _ => true)
      (fun e _ => vennIdx_lt8 w e)
    have hfil : (List.range 8).filter (fun _ => true) = List.range 8 := by decide
    rw [hfil] at hsum
    have hcongr : (List.range 8).map (vennBucket w) =
        (List.range 8).map (fun idx => ((pairsOf (maskElems R)).filter (fun e => vennIdx w e == idx)).length) :=
      rfl
    rw [hcongr, hsum]
    have hfil2 : (pairsOf (maskElems R)).filter (fun _ => true) = pairsOf (maskElems R) := by
      induction pairsOf (maskElems R) with | nil => rfl | cons x xs ih => simp [ih]
    rw [hfil2, hp2_eq]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hc2_char 1 (by simp) _ fun e => (vennIdx_bit_iff w e).1.symm
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hc2_char 2 (by simp) _ fun e => (vennIdx_bit_iff w e).2.1.symm
      · simp at hp; subst hp
        exact hc2_char 4 (by simp) _ fun e => (vennIdx_bit_iff w e).2.2.1.symm
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hc2_char 3 (by simp) _ fun e => (hin3 e).trans (vennIdx_bit_iff w e).2.2.2.1.symm
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hc2_char 5 (by simp) _ fun e => (hin5 e).trans (vennIdx_bit_iff w e).2.2.2.2.1.symm
      · simp at hp; subst hp
        exact hc2_char 6 (by simp) _ fun e => (hin6 e).trans (vennIdx_bit_iff w e).2.2.2.2.2.1.symm
  · have hc := hc2_char 7 (by simp) (fun idx => idx == 7)
      (fun e => (hin7 e).trans (vennIdx_bit_iff w e).2.2.2.2.2.2.symm)
    have hfil : (List.range 8).filter (fun idx => idx == 7) = [7] := by decide
    rw [hfil, List.map_singleton, List.sum_singleton] at hc
    exact hc
  · have hfb := lem_p4_fiber_bounds w
    dsimp only at hfb; rw [hm] at hfb
    exact (hfb.2.1 3 (by decide) (by decide)).1
  · have hfb := lem_p4_fiber_bounds w
    dsimp only at hfb; rw [hm] at hfb
    exact (hfb.2.1 5 (by decide) (by decide)).1
  · let F3 := fiberTrace w.F' K 3
    let F5 := fiberTrace w.F' K 5
    have hF3_nd := fiberTrace_nodup w.hF'.1.1.1 K 3
    have hF5_nd := fiberTrace_nodup w.hF'.1.1.1 K 5
    have hF3_uc := fiberTrace_unionClosed w.hF'.1.1.2.2.2 K 3
    have hF5_uc := fiberTrace_unionClosed w.hF'.1.1.2.2.2 K 5
    have hbitK : ∀ j < 3, memBit j K = true := fun j hj => by
      rw [hK7]; change Nat.testBit 7 j = true
      match j with | 0 => decide | 1 => decide | 2 => decide | _ + 3 => omega
    have hcoatom_mem : ∀ j < 3,
        let C := maxAvoid w.F' j
        C ∈ w.F' ∧ (C &&& K) = (7 ^^^ (1 <<< j)) ∧ sdiffMask C K = R := by
      intro j hj
      have hjK : memBit j K = true := hbitK j hj
      have hC_eq := thm_critical_coatom w.hF' w.hlen' w.hle' hjK
      have ht9 := lem_min5_t_ge_9 w.hF' w.hlen'
      have hlenF := w.hlen'
      have hC_mem : maxAvoid w.F' j ∈ w.F' :=
        maxAvoid_mem w.hF'.1.1.2.2.2 (by have := w.hle' j; omega)
      have hCK : (maxAvoid w.F' j &&& K) = (7 ^^^ (1 <<< j)) := by
        rw [hC_eq, hK7]
        apply mask_ext.mp; intro z
        rw [memBit_and, memBit_sdiffMask]
        cases hz7 : memBit z 7 with
        | false =>
          have hxor : memBit z (7 ^^^ (1 <<< j)) = false := by
            rw [memBit, Nat.testBit_xor]
            have h1 : (1 <<< j).testBit z = false := by
              change memBit z (1 <<< j) = false
              rw [memBit_one_shiftLeft]
              cases hzj : (z == j) with
              | false => rfl
              | true =>
                have hzeq := beq_iff_eq.mp hzj; subst hzeq
                have := hbitK z hj; rw [hK7] at this; rw [this] at hz7; cases hz7
            rw [show (7 : Nat).testBit z = false from hz7, h1]; rfl
          simp [hxor]
        | true =>
          have hzK' : memBit z K = true := by rw [hK7]; exact hz7
          have hzU1 : memBit z (unionAll w.F') = true :=
            memBit_of_subsetMask (critMask_sub_unionAll w.F' w.t) hzK'
          rw [memBit_one_shiftLeft]
          have hxor : memBit z (7 ^^^ (1 <<< j)) = !(z == j) := by
            rw [memBit, Nat.testBit_xor]
            have h7t : (7 : Nat).testBit z = true := hz7
            have h1t : (1 <<< j).testBit z = (z == j) := by
              change memBit z (1 <<< j) = (z == j); exact memBit_one_shiftLeft j z
            rw [h7t, h1t]; cases (z == j) <;> rfl
          simp [hzU1, hxor]
      have hsd : sdiffMask (maxAvoid w.F' j) K = R := by
        rw [hC_eq]
        apply mask_ext.mp; intro z
        simp only [R, memBit_sdiffMask, memBit_one_shiftLeft]
        cases hzK : memBit z K with
        | false =>
          have hzj : (z == j) = false := by
            cases hb : (z == j) with
            | false => rfl
            | true => rw [beq_iff_eq.mp hb] at hzK; rw [hbitK j hj] at hzK; cases hzK
          simp [hzj]
        | true => simp
      exact ⟨hC_mem, hCK, hsd⟩
    have hR_in_F3 : R ∈ F3 := by
      obtain ⟨hCm, hCK, hsd⟩ := hcoatom_mem 2 (by omega)
      rw [← hsd]
      exact List.mem_map.mpr ⟨maxAvoid w.F' 2,
        List.mem_filter.mpr ⟨hCm, beq_iff_eq.mpr (by simpa using hCK)⟩, rfl⟩
    have hR_in_F5 : R ∈ F5 := by
      obtain ⟨hCm, hCK, hsd⟩ := hcoatom_mem 1 (by omega)
      rw [← hsd]
      exact List.mem_map.mpr ⟨maxAvoid w.F' 1,
        List.mem_filter.mpr ⟨hCm, beq_iff_eq.mpr (by simpa using hCK)⟩, rfl⟩
    let F3' := F3.filter (· != R)
    let F5' := F5.filter (· != R)
    have hF3'_len : F3'.length = F3.length - 1 := by
      have hsp := length_filter_add_not F3 (· == R)
      have hsing := nodup_filter_eq_singleton_local hF3_nd hR_in_F3 (· == R) (fun y => by simp)
      rw [hsing, List.length_singleton] at hsp
      have heq : F3.filter (fun x => !(x == R)) = F3' := List.filter_congr fun _ _ => rfl
      rw [heq] at hsp; omega
    have hF5'_len : F5'.length = F5.length - 1 := by
      have hsp := length_filter_add_not F5 (· == R)
      have hsing := nodup_filter_eq_singleton_local hF5_nd hR_in_F5 (· == R) (fun y => by simp)
      rw [hsing, List.length_singleton] at hsp
      have heq : F5.filter (fun x => !(x == R)) = F5' := List.filter_congr fun _ _ => rfl
      rw [heq] at hsp; omega
    let av3 := fun u => F3.filter (fun X => !memBit u X)
    let av5 := fun u => F5.filter (fun X => !memBit u X)
    let Y3 := fun u => unionAll (av3 u)
    let Y5 := fun u => unionAll (av5 u)
    have hji_k3 : ∀ u, memBit u R = true → ∀ j < 3,
        ∃ J ∈ w.F', isJI w.F' J = true ∧ memBit u J = false ∧ (J &&& K) = (1 <<< j) := by
      intro u huR j hj
      obtain ⟨J, hJF, hJji, huJ, hjJ⟩ := exists_ji_avoiding_hitting w huR (hbitK j hj)
      have hJwt := k3_ji_wt w hm hJji
      have hJK : (J &&& K) = (1 <<< j) := by
        rw [hK7]
        have hj7 : memBit j 7 = true := by rw [← hK7]; exact hbitK j hj
        have hjJK : memBit j (J &&& 7) = true := by rw [memBit_and, hjJ, hj7]; rfl
        have hpos : 1 ≤ maskCard (J &&& 7) := maskCard_pos_iff.mpr fun h0 => by
          rw [h0, memBit_zero] at hjJK; cases hjJK
        refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
          (by rw [maskCard_one_shiftLeft]; omega)).symm
        rw [memBit_one_shiftLeft] at hz
        have hzj : z = j := beq_iff_eq.mp hz
        subst hzj; exact hjJK
      exact ⟨J, hJF, hJji, huJ, hJK⟩
    have huc_av : ∀ B, UnionClosed B → ∀ u, UnionClosed (B.filter (fun X => !memBit u X)) := by
      intro B hBuc u a ha b hb
      have ha' := List.mem_filter.mp ha
      have hb' := List.mem_filter.mp hb
      have hau : memBit u a = false := by simpa using ha'.2
      have hbu : memBit u b = false := by simpa using hb'.2
      exact List.mem_filter.mpr ⟨hBuc a ha'.1 b hb'.1, by simp [memBit_or, hau, hbu]⟩
    have himg : ∀ u ∈ maskElems R, (Y3 u, Y5 u) ∈ F3'.flatMap (fun x => F5'.map (fun y => (x, y))) := by
      intro u hu
      have huR : memBit u R = true := mem_maskElems.mp hu
      obtain ⟨J0, hJ0F, _, huJ0, hJ0K⟩ := hji_k3 u huR 0 (by omega)
      obtain ⟨J1, hJ1F, _, huJ1, hJ1K⟩ := hji_k3 u huR 1 (by omega)
      obtain ⟨J2, hJ2F, _, huJ2, hJ2K⟩ := hji_k3 u huR 2 (by omega)
      have hne3 : av3 u ≠ [] := by
        let X01 := sdiffMask (J0 ||| J1) K
        have h01F : J0 ||| J1 ∈ w.F' := w.hF'.1.1.2.2.2 J0 hJ0F J1 hJ1F
        have h01K : ((J0 ||| J1) &&& K) = 3 := by
          rw [and_or_distrib_right_mask, hJ0K, hJ1K]; decide
        have hX01 : X01 ∈ av3 u := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨J0 ||| J1, List.mem_filter.mpr ⟨h01F, beq_iff_eq.mpr h01K⟩, rfl⟩,
           by simp [X01, memBit_sdiffMask, memBit_or, huJ0, huJ1]⟩
        intro hem; rw [hem] at hX01; cases hX01
      have hne5 : av5 u ≠ [] := by
        let X02 := sdiffMask (J0 ||| J2) K
        have h02F : J0 ||| J2 ∈ w.F' := w.hF'.1.1.2.2.2 J0 hJ0F J2 hJ2F
        have h02K : ((J0 ||| J2) &&& K) = 5 := by
          rw [and_or_distrib_right_mask, hJ0K, hJ2K]; decide
        have hX02 : X02 ∈ av5 u := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨J0 ||| J2, List.mem_filter.mpr ⟨h02F, beq_iff_eq.mpr h02K⟩, rfl⟩,
           by simp [X02, memBit_sdiffMask, memBit_or, huJ0, huJ2]⟩
        intro hem; rw [hem] at hX02; cases hX02
      have hY3_mem : Y3 u ∈ av3 u := unionAll_mem hne3 (huc_av F3 hF3_uc u)
      have hY5_mem : Y5 u ∈ av5 u := unionAll_mem hne5 (huc_av F5 hF5_uc u)
      have hY3_F3' : Y3 u ∈ F3' := List.mem_filter.mpr
        ⟨(List.mem_filter.mp hY3_mem).1, bne_iff_ne.mpr fun heq => by
          have := (List.mem_filter.mp hY3_mem).2
          rw [heq, huR] at this; cases this⟩
      have hY5_F5' : Y5 u ∈ F5' := List.mem_filter.mpr
        ⟨(List.mem_filter.mp hY5_mem).1, bne_iff_ne.mpr fun heq => by
          have := (List.mem_filter.mp hY5_mem).2
          rw [heq, huR] at this; cases this⟩
      exact List.mem_flatMap.mpr ⟨Y3 u, hY3_F3', List.mem_map.mpr ⟨Y5 u, hY5_F5', rfl⟩⟩
    have hY_union : ∀ u, memBit u R = true →
        Y3 u ||| Y5 u = sdiffMask (maxAvoid w.F' u) K := by
      intro u huR
      have huK : memBit u K = false := by
        rw [memBit_sdiffMask, Bool.and_eq_true] at huR; simpa using huR.2
      have hsub1 : subsetMask (Y3 u ||| Y5 u) (sdiffMask (maxAvoid w.F' u) K) = true := by
        rw [or_subsetMask_iff]
        have hsub_av : ∀ q, subsetMask q K = true →
            ∀ X ∈ (fiberTrace w.F' K q).filter (fun X => !memBit u X),
            subsetMask X (sdiffMask (maxAvoid w.F' u) K) = true := by
          intro q hqK X hX
          have hX' := List.mem_filter.mp hX
          have huX : memBit u X = false := by simpa using hX'.2
          have hX_orig := (fiberTrace_mem_iff hqK).mp hX'.1
          have hXK_disj : (X &&& K) = 0 := by
            unfold fiberTrace at hX'
            rw [List.mem_map] at hX'
            rcases hX'.1 with ⟨A, _, rfl⟩
            exact and_sdiffMask_right A K
          have hu_orig : memBit u (X ||| q) = false := by
            rw [memBit_or, huX]
            cases huq : memBit u q with
            | false => rfl
            | true => rw [memBit_of_subsetMask hqK huq] at huK; cases huK
          have hsub_max := subset_maxAvoid hX_orig.2 hu_orig
          rw [subsetMask_iff]; intro z hz
          rw [memBit_sdiffMask, Bool.and_eq_true]
          refine ⟨memBit_of_subsetMask hsub_max (by rw [memBit_or, hz]; rfl), ?_⟩
          have hzk := congrArg (memBit z) hXK_disj
          rw [memBit_and, memBit_zero, hz, Bool.true_and] at hzk
          simp [hzk]
        exact ⟨unionAll_subset_iff.mpr (hsub_av 3 (by rw [hK7]; decide)),
               unionAll_subset_iff.mpr (hsub_av 5 (by rw [hK7]; decide))⟩
      have hsub2 : subsetMask (sdiffMask (maxAvoid w.F' u) K) (Y3 u ||| Y5 u) = true := by
        rw [subsetMask_iff]; intro z hz
        rw [memBit_sdiffMask, Bool.and_eq_true] at hz
        have hzm := hz.1
        have hzK : memBit z K = false := by simpa using hz.2
        have ht9 := lem_min5_t_ge_9 w.hF' w.hlen'
        have hlenF := w.hlen'
        have hmax_mem : maxAvoid w.F' u ∈ w.F' :=
          maxAvoid_mem w.hF'.1.1.2.2.2 (by have := w.hle' u; omega)
        obtain ⟨J, hJF, hJji, hJsub, hzJ⟩ := exists_ji_hitting_sub hmax_mem hzm
        have huJ : memBit u J = false := by
          cases h : memBit u J with
          | false => rfl
          | true => have := memBit_of_subsetMask hJsub h; rw [maxAvoid_avoid] at this; cases this
        obtain ⟨J0, hJ0F, _, huJ0, hJ0K⟩ := hji_k3 u huR 0 (by omega)
        obtain ⟨J1, hJ1F, _, huJ1, hJ1K⟩ := hji_k3 u huR 1 (by omega)
        have hJ_wt := k3_ji_wt w hm hJji
        rw [← hK7] at hJ_wt
        have hz_in_sdiff : ∀ A, subsetMask J A = true → memBit z (sdiffMask A K) = true := by
          intro A hJA
          rw [memBit_sdiffMask, Bool.and_eq_true]
          exact ⟨memBit_of_subsetMask hJA hzJ, by simp [hzK]⟩
        have hucF := w.hF'.1.1.2.2.2
        by_cases hJK0 : (J &&& K) = 0
        · let A := J ||| (J0 ||| J1)
          have hAF : A ∈ w.F' := hucF J hJF (J0 ||| J1) (hucF J0 hJ0F J1 hJ1F)
          have hAK : (A &&& K) = 3 := by
            dsimp only [A]
            rw [and_or_distrib_right_mask, and_or_distrib_right_mask, hJK0, hJ0K, hJ1K]; decide
          have hsd_mem : sdiffMask A K ∈ av3 u := List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hAF, beq_iff_eq.mpr hAK⟩, rfl⟩,
             by simp [memBit_sdiffMask, A, memBit_or, huJ, huJ0, huJ1]⟩
          have hz_Y3 := memBit_of_subsetMask (subset_unionAll hsd_mem)
            (hz_in_sdiff A (subsetMask_or_left J _))
          rw [memBit_or, hz_Y3]; rfl
        · have hcard1 : maskCard (J &&& K) = 1 := by
            have := maskCard_pos_iff.mpr hJK0; omega
          obtain ⟨j, hjJK⟩ := bits_ge1_local (m := J &&& K) (by omega)
          have hJK_eq : (J &&& K) = 1 <<< j := by
            refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun x hx => ?_)
              (by rw [maskCard_one_shiftLeft, hcard1])).symm
            rw [memBit_one_shiftLeft] at hx
            have hxj : x = j := beq_iff_eq.mp hx
            subst hxj; exact hjJK
          have hjK : memBit j K = true := by
            rw [memBit_and, Bool.and_eq_true] at hjJK; exact hjJK.2
          have hj3 : j < 3 := by
            rw [hK7, show (7 : Nat) = (1 <<< 3) - 1 from by decide,
              memBit_two_pow_sub_one_local, decide_eq_true_eq] at hjK
            exact hjK
          have hcase_j : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hcase_j with rfl | rfl | rfl
          · let A := J ||| J1
            have hAF : A ∈ w.F' := hucF J hJF J1 hJ1F
            have hAK : (A &&& K) = 3 := by
              dsimp only [A]; rw [and_or_distrib_right_mask, hJK_eq, hJ1K]; decide
            have hsd_mem : sdiffMask A K ∈ av3 u := List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hAF, beq_iff_eq.mpr hAK⟩, rfl⟩,
               by simp [memBit_sdiffMask, A, memBit_or, huJ, huJ1]⟩
            have hz_Y3 := memBit_of_subsetMask (subset_unionAll hsd_mem)
              (hz_in_sdiff A (subsetMask_or_left J J1))
            rw [memBit_or, hz_Y3]; rfl
          · let A := J ||| J0
            have hAF : A ∈ w.F' := hucF J hJF J0 hJ0F
            have hAK : (A &&& K) = 3 := by
              dsimp only [A]; rw [and_or_distrib_right_mask, hJK_eq, hJ0K]; decide
            have hsd_mem : sdiffMask A K ∈ av3 u := List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hAF, beq_iff_eq.mpr hAK⟩, rfl⟩,
               by simp [memBit_sdiffMask, A, memBit_or, huJ, huJ0]⟩
            have hz_Y3 := memBit_of_subsetMask (subset_unionAll hsd_mem)
              (hz_in_sdiff A (subsetMask_or_left J J0))
            rw [memBit_or, hz_Y3]; rfl
          · let A := J ||| J0
            have hAF : A ∈ w.F' := hucF J hJF J0 hJ0F
            have hAK : (A &&& K) = 5 := by
              dsimp only [A]; rw [and_or_distrib_right_mask, hJK_eq, hJ0K]; decide
            have hsd_mem : sdiffMask A K ∈ av5 u := List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hAF, beq_iff_eq.mpr hAK⟩, rfl⟩,
               by simp [memBit_sdiffMask, A, memBit_or, huJ, huJ0]⟩
            have hz_Y5 := memBit_of_subsetMask (subset_unionAll hsd_mem)
              (hz_in_sdiff A (subsetMask_or_left J J0))
            rw [memBit_or, hz_Y5, Bool.or_true]
      exact subsetMask_antisymm hsub1 hsub2
    have hinj : ∀ u ∈ maskElems R, ∀ v ∈ maskElems R, (Y3 u, Y5 u) = (Y3 v, Y5 v) → u = v := by
      intro u hu v hv heq
      have huR := mem_maskElems.mp hu
      have hvR := mem_maskElems.mp hv
      have hu_or : Y3 u ||| Y5 u = Y3 v ||| Y5 v := by
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2; rw [h1, h2]
      rw [hY_union u huR, hY_union v hvR] at hu_or
      have ht9 := lem_min5_t_ge_9 w.hF' w.hlen'
      have hK_sub_max : ∀ w0, memBit w0 R = true → subsetMask K (maxAvoid w.F' w0) = true := by
        intro w0 hw0R
        rw [memBit_sdiffMask, Bool.and_eq_true] at hw0R
        have hw0U := hw0R.1
        have hw0K : memBit w0 K = false := by simpa using hw0R.2
        rw [subsetMask_iff]; intro x hxK
        have ⟨hxU, hfx⟩ := (memBit_critMask_iff w.F' w.t x).mp hxK
        have hne : x ≠ w0 := fun h => by subst h; rw [hxK] at hw0K; cases hw0K
        exact crit_mem_maxAvoid w.hF' w.hle' w.hlen' hxU hw0U hfx hne
      have hmax_eq : maxAvoid w.F' u = maxAvoid w.F' v := by
        have h1 := congrArg (· ||| K) hu_or
        rw [Nat.or_comm (sdiffMask (maxAvoid w.F' u) K) K,
            Nat.or_comm (sdiffMask (maxAvoid w.F' v) K) K,
            or_sdiffMask_of_subset (hK_sub_max u huR),
            or_sdiffMask_of_subset (hK_sub_max v hvR)] at h1
        exact h1
      have huU : memBit u (unionAll w.F') = true := by
        rw [memBit_sdiffMask, Bool.and_eq_true] at huR; exact huR.1
      have hvU : memBit v (unionAll w.F') = true := by
        rw [memBit_sdiffMask, Bool.and_eq_true] at hvR; exact hvR.1
      exact Classical.byContradiction fun hne => maxAvoid_ne_of_ne w.hF' huU hvU hne hmax_eq
    have hcard := card_le_of_injOn (fun u => (Y3 u, Y5 u)) (maskElems_nodup R) himg hinj
    have hprod_len : (F3'.flatMap (fun x => F5'.map (fun y => (x, y)))).length =
        F3'.length * F5'.length := by
      clear hcard himg hinj hY_union
      induction F3' with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          ih, Nat.succ_mul]
        omega
    rw [hprod_len, hF3'_len, hF5'_len] at hcard
    change maskCard R ≤ (F3.length - 1) * (F5.length - 1) at hcard
    rwa [hR_card] at hcard

/-! ## Exported Block 5: `lem_p4_k4_venn` (`rVenn`, `r15`, `rTops` for `K4_*`) -/

theorem lem_p4_k4_venn (w : CanonicalP4Witness) (hm : w.mode ≠ .K_eq_3) :
    let K := critMask w.F' w.t
    let R := sdiffMask (unionAll w.F') K
    let r := w.n - 4
    let p2 := (r * (r - 1)) / 2
    let c2 := fun p => c2Count (barFamily R (fiberTrace w.F' K p)) R
    let ge := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
    (∀ p ∈ ge, ∀ q ∈ ge, c2 p + c2 q ≤ p2 + c2 (p ||| q)) ∧
    c2 7 + c2 11 + c2 13 + c2 14 ≤ p2 + 3 * c2 15 ∧
    (∀ top ∈ [7, 11, 13, 14],
      ((ge.filter (fun p => pop4 p == 2 && (p &&& top) == p)).map c2).sum ≤ p2 + 2 * c2 top) := by
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  let r := w.n - 4
  let p2 := (r * (r - 1)) / 2
  have hR_card : maskCard R = r := by
    have := p4_R_card w
    cases hw : w.mode <;> simp [hw] at hm this <;> exact this
  let E := pairsOf (maskElems R)
  have hE_len : E.length = p2 := by
    have hlp := length_pairsOf (maskElems R)
    change 2 * E.length = maskCard R * (maskCard R - 1) at hlp
    rw [hR_card] at hlp
    dsimp only [p2]; omega
  let ind : Nat → (Nat × Nat) → Nat := fun p e => if inFiberC2 w p e then 1 else 0
  have hc2_sum : ∀ p, c2Count (barFamily R (fiberTrace w.F' K p)) R = (E.map (ind p)).sum := by
    intro p
    rw [c2Count_eq_filter_inFiberC2]
    exact (sum_if_filter_local E (fun e => inFiberC2 w p e)).symm
  have hvenn_all : ∀ p q, c2Count (barFamily R (fiberTrace w.F' K p)) R +
      c2Count (barFamily R (fiberTrace w.F' K q)) R ≤
      p2 + c2Count (barFamily R (fiberTrace w.F' K (p ||| q))) R := by
    intro p q
    rw [hc2_sum p, hc2_sum q, hc2_sum (p ||| q), ← hE_len]
    rw [← list_sum_map_add_nat E (ind p) (ind q)]
    have hconst := list_sum_map_const_nat E 1
    rw [Nat.mul_one] at hconst
    rw [← hconst, ← list_sum_map_add_nat E (fun _ => 1) (ind (p ||| q))]
    apply list_sum_map_le_nat E
    intro e _
    dsimp only [ind]
    cases hp : inFiberC2 w p e <;> cases hq : inFiberC2 w q e
    · simp
    · simp
    · simp
    · have hpq := inFiberC2_or w p q hp hq
      simp [hpq]
  refine ⟨fun p _ q _ => hvenn_all p q, ?_, ?_⟩
  · change c2Count (barFamily R (fiberTrace w.F' K 7)) R +
        c2Count (barFamily R (fiberTrace w.F' K 11)) R +
        c2Count (barFamily R (fiberTrace w.F' K 13)) R +
        c2Count (barFamily R (fiberTrace w.F' K 14)) R ≤
        p2 + 3 * c2Count (barFamily R (fiberTrace w.F' K 15)) R
    rw [hc2_sum 7, hc2_sum 11, hc2_sum 13, hc2_sum 14, hc2_sum 15, ← hE_len]
    have hconst := list_sum_map_const_nat E 1
    rw [Nat.mul_one] at hconst
    rw [← list_sum_map_add_nat E, ← list_sum_map_add_nat E, ← list_sum_map_add_nat E]
    rw [← list_sum_map_mul_nat E 3 (ind 15), ← hconst, ← list_sum_map_add_nat E]
    apply list_sum_map_le_nat E
    intro e _
    dsimp only [ind]
    have h7_11 : (7 ||| 11) = 15 := by decide
    have h7_13 : (7 ||| 13) = 15 := by decide
    have h7_14 : (7 ||| 14) = 15 := by decide
    have h11_13 : (11 ||| 13) = 15 := by decide
    have h11_14 : (11 ||| 14) = 15 := by decide
    have h13_14 : (13 ||| 14) = 15 := by decide
    cases h15 : inFiberC2 w 15 e
    · have hno : ∀ a b, (a ||| b) = 15 → inFiberC2 w a e = true → inFiberC2 w b e = true → False := by
        intro a b hor ha hb
        have := inFiberC2_or w a b ha hb
        rw [hor, h15] at this; cases this
      cases h7 : inFiberC2 w 7 e <;> cases h11 : inFiberC2 w 11 e <;>
        cases h13 : inFiberC2 w 13 e <;> cases h14 : inFiberC2 w 14 e
      all_goals first | (simp; first | done | omega) |
        exact False.elim (hno 7 11 h7_11 h7 h11) |
        exact False.elim (hno 7 13 h7_13 h7 h13) |
        exact False.elim (hno 7 14 h7_14 h7 h14) |
        exact False.elim (hno 11 13 h11_13 h11 h13) |
        exact False.elim (hno 11 14 h11_14 h11 h14) |
        exact False.elim (hno 13 14 h13_14 h13 h14)
    · cases h7 : inFiberC2 w 7 e <;> cases h11 : inFiberC2 w 11 e <;>
        cases h13 : inFiberC2 w 13 e <;> cases h14 : inFiberC2 w 14 e <;>
        (simp; first | done | omega)
  · intro top htop
    have h3 : ∀ a b c : Nat, (a ||| b) = top → (a ||| c) = top → (b ||| c) = top →
        c2Count (barFamily R (fiberTrace w.F' K a)) R +
        (c2Count (barFamily R (fiberTrace w.F' K b)) R +
         c2Count (barFamily R (fiberTrace w.F' K c)) R) ≤
        p2 + 2 * c2Count (barFamily R (fiberTrace w.F' K top)) R := by
      intro a b c hab hac hbc
      rw [hc2_sum a, hc2_sum b, hc2_sum c, hc2_sum top, ← hE_len]
      have hconst := list_sum_map_const_nat E 1
      rw [Nat.mul_one] at hconst
      rw [← list_sum_map_add_nat E, ← list_sum_map_add_nat E]
      rw [← list_sum_map_mul_nat E 2 (ind top), ← hconst, ← list_sum_map_add_nat E]
      apply list_sum_map_le_nat E
      intro e _
      dsimp only [ind]
      cases ht : inFiberC2 w top e
      · have hno : ∀ x y, (x ||| y) = top → inFiberC2 w x e = true → inFiberC2 w y e = true → False := by
          intro x y hor hx hy
          have := inFiberC2_or w x y hx hy
          rw [hor, ht] at this; cases this
        cases ha : inFiberC2 w a e <;> cases hb : inFiberC2 w b e <;> cases hc : inFiberC2 w c e
        all_goals first | (simp; first | done | omega) |
          exact False.elim (hno a b hab ha hb) |
          exact False.elim (hno a c hac ha hc) |
          exact False.elim (hno b c hbc hb hc)
      · cases ha : inFiberC2 w a e <;> cases hb : inFiberC2 w b e <;> cases hc : inFiberC2 w c e <;>
          (simp; first | done | omega)
    rcases List.mem_cons.mp htop with rfl | htop
    · have heq : ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15].filter
          (fun p => pop4 p == 2 && (p &&& 7) == p)) = [3, 5, 6] := by decide
      rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact h3 3 5 6 (by decide) (by decide) (by decide)
    · rcases List.mem_cons.mp htop with rfl | htop
      · have heq : ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15].filter
            (fun p => pop4 p == 2 && (p &&& 11) == p)) = [3, 9, 10] := by decide
        rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        exact h3 3 9 10 (by decide) (by decide) (by decide)
      · rcases List.mem_cons.mp htop with rfl | htop
        · have heq : ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15].filter
              (fun p => pop4 p == 2 && (p &&& 13) == p)) = [5, 9, 12] := by decide
          rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          exact h3 5 9 12 (by decide) (by decide) (by decide)
        · simp at htop; subst htop
          have heq : ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15].filter
              (fun p => pop4 p == 2 && (p &&& 14) == p)) = [6, 10, 12] := by decide
          rw [heq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          exact h3 6 10 12 (by decide) (by decide) (by decide)

/-! ## Exported Block 6: `lem_p4_k4_n20a_and_n19b` (`rN20a`, `rN19b` for `K4_*`) -/

private theorem h2_disjoint_diffs (B : Family) (hnd : B.Nodup) (huc : UnionClosed B)
    (hH2 : HeightAtMost B 2) (hge2 : B.length ≥ 2) :
    let M := unionAll B
    let rest := B.filter (· != M)
    let rep : Nat → Nat := fun A => (maskElems (sdiffMask M A)).headD 0
    M ∈ B ∧ rest.Nodup ∧ rest.length + 1 = B.length ∧
    (∀ A ∈ rest, memBit (rep A) M = true ∧ memBit (rep A) A = false) ∧
    (∀ A1 ∈ rest, ∀ A2 ∈ rest, A1 ≠ A2 → memBit (rep A1) A2 = true) := by
  intro M rest rep
  have hne : B ≠ [] := fun h => by rw [h, List.length_nil] at hge2; omega
  have hM : M ∈ B := unionAll_mem hne huc
  have hrest_nd : rest.Nodup := hnd.filter _
  have hrest_len : rest.length + 1 = B.length := by
    have hsp := length_filter_add_not B (· == M)
    have hsing := nodup_filter_eq_singleton_local hnd hM (· == M) (fun y => by simp)
    rw [hsing, List.length_singleton] at hsp
    have heq : B.filter (fun x => !(x == M)) = rest := List.filter_congr fun _ _ => rfl
    rw [heq] at hsp; omega
  have hrep_prop : ∀ A ∈ rest, memBit (rep A) M = true ∧ memBit (rep A) A = false := by
    intro A hA
    have hA' := List.mem_filter.mp hA
    have hAM : subsetMask A M = true := subset_unionAll hA'.1
    have hneM : A ≠ M := bne_iff_ne.mp hA'.2
    have hsd_ne0 : sdiffMask M A ≠ 0 := fun h0 => by
      have hsubMA : subsetMask M A = true := subsetMask_iff.mpr fun z hz => by
        have hz0 := congrArg (memBit z) h0
        rw [memBit_sdiffMask, memBit_zero, hz] at hz0
        simpa using hz0
      exact hneM (subsetMask_antisymm hAM hsubMA)
    have hpos := maskCard_pos_iff.mpr hsd_ne0
    have hmem : rep A ∈ maskElems (sdiffMask M A) := by
      dsimp only [rep]
      match hL : maskElems (sdiffMask M A) with
      | [] => unfold maskCard at hpos; rw [hL] at hpos; simp at hpos
      | x :: _ => simp
    have hbit := mem_maskElems.mp hmem
    rw [memBit_sdiffMask, Bool.and_eq_true] at hbit
    exact ⟨hbit.1, by simpa using hbit.2⟩
  have hdisj : ∀ A1 ∈ rest, ∀ A2 ∈ rest, A1 ≠ A2 → memBit (rep A1) A2 = true := by
    intro A1 h1 A2 h2 hne12
    exact Classical.byContradiction fun hf => by
      have hA2f : memBit (rep A1) A2 = false := by cases h : memBit (rep A1) A2 <;> simp_all
      have h1' := List.mem_filter.mp h1
      have h2' := List.mem_filter.mp h2
      have h12B : A1 ||| A2 ∈ B := huc A1 h1'.1 A2 h2'.1
      have h1p := hrep_prop A1 h1
      have h12_av : memBit (rep A1) (A1 ||| A2) = false := by
        rw [memBit_or, h1p.2, hA2f]; rfl
      have h12_neM : (A1 ||| A2) ≠ M := fun heq => by
        rw [heq, h1p.1] at h12_av; cases h12_av
      have h12_subM : strictSubsetMask (A1 ||| A2) M = true :=
        strictSubsetMask_iff.mpr ⟨h12_neM, subset_unionAll h12B⟩
      by_cases h1eq : A1 = (A1 ||| A2)
      · have h2ne : A2 ≠ (A1 ||| A2) := fun h2eq => hne12 (h1eq.trans h2eq.symm)
        have hst : strictSubsetMask A2 (A1 ||| A2) = true :=
          strictSubsetMask_iff.mpr ⟨h2ne, subsetMask_or_right A1 A2⟩
        have hch : StrictChain [A2, A1 ||| A2, M] :=
          StrictChain.cons hst (StrictChain.cons h12_subM (StrictChain.singleton M))
        have hc : ∀ x ∈ [A2, A1 ||| A2, M], x ∈ B := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact h2'.1
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact h12B
            · simp at hx; subst hx; exact hM
        have := hH2 _ hc hch; simp at this
      · have hst : strictSubsetMask A1 (A1 ||| A2) = true :=
          strictSubsetMask_iff.mpr ⟨h1eq, subsetMask_or_left A1 A2⟩
        have hch : StrictChain [A1, A1 ||| A2, M] :=
          StrictChain.cons hst (StrictChain.cons h12_subM (StrictChain.singleton M))
        have hc : ∀ x ∈ [A1, A1 ||| A2, M], x ∈ B := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact h1'.1
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact h12B
            · simp at hx; subst hx; exact hM
        have := hH2 _ hc hch; simp at this
  exact ⟨hM, hrest_nd, hrest_len, hrep_prop, hdisj⟩

private theorem k4_ji_wt (w : CanonicalP4Witness) (hm : w.mode ≠ .K_eq_3)
    {J : Nat} (hJ : isJI w.F' J = true) : maskCard (J &&& 15) ≤ 2 := by
  rcases w with ⟨_, mode, _, _, _, _, _, _, _, _, hJI_wt, _, _⟩
  dsimp only at hm
  have h := hJI_wt J hJ
  cases mode
  · exact False.elim (hm rfl)
  · exact h
  · exact h

private theorem k4_star_ji_leaf_or (w : CanonicalP4Witness) (hstar : w.mode = .K4_Star)
    {j J : Nat} (hj : j ∈ [1, 2, 3]) (hJji : isJI w.F' J = true) (hjJ : memBit j J = true) :
    (J &&& 15) = (1 <<< j) ∨ (J &&& 15) = (1 ||| (1 <<< j)) := by
  have hJwt := k4_ji_wt w (fun h => by rw [hstar] at h; cases h) hJji
  have hJst := w.hStar hstar J hJji
  have hbit15 : ∀ k ∈ [0, 1, 2, 3], memBit k 15 = true := fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk; · decide
    rcases List.mem_cons.mp hk with rfl | hk; · decide
    rcases List.mem_cons.mp hk with rfl | hk; · decide
    simp at hk; subst hk; decide
  have hj15 : memBit j (J &&& 15) = true := by
    rw [memBit_and, hjJ]
    exact hbit15 j (by simp at hj; rcases hj with rfl | rfl | rfl <;> simp)
  have hno : ∀ k ∈ [1, 2, 3], k ≠ j → memBit k (J &&& 15) = false := by
    intro k hk hkj
    exact Classical.byContradiction fun hkt => by
      have hkt' : memBit k (J &&& 15) = true := by cases h : memBit k (J &&& 15) <;> simp_all
      have hdisj : ((1 <<< k) &&& (1 <<< j)) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
        by_cases hzk : z = k <;> simp [hzk, hkj]
      have hsub : subsetMask ((1 <<< k) ||| (1 <<< j)) (J &&& 15) = true :=
        or_subsetMask_iff.mpr
          ⟨subsetMask_iff.mpr fun z hz => by
            rw [memBit_one_shiftLeft] at hz; have hzk : z = k := beq_iff_eq.mp hz; subst hzk; exact hkt',
           subsetMask_iff.mpr fun z hz => by
            rw [memBit_one_shiftLeft] at hz; have hzj : z = j := beq_iff_eq.mp hz; subst hzj; exact hj15⟩
      have hc2 := maskCard_le_of_subset hsub
      rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hc2
      have heq := eq_of_subset_of_maskCard_eq hsub
        (by rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft]; omega)
      simp at hk hj
      rcases hk with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact False.elim (hkj rfl) |
          (rw [show (1 <<< 1 ||| 1 <<< 2) = 6 from by decide] at heq; exact hJst.1 heq.symm) |
          (rw [show (1 <<< 2 ||| 1 <<< 1) = 6 from by decide] at heq; exact hJst.1 heq.symm) |
          (rw [show (1 <<< 1 ||| 1 <<< 3) = 10 from by decide] at heq; exact hJst.2.1 heq.symm) |
          (rw [show (1 <<< 3 ||| 1 <<< 1) = 10 from by decide] at heq; exact hJst.2.1 heq.symm) |
          (rw [show (1 <<< 2 ||| 1 <<< 3) = 12 from by decide] at heq; exact hJst.2.2 heq.symm) |
          (rw [show (1 <<< 3 ||| 1 <<< 2) = 12 from by decide] at heq; exact hJst.2.2 heq.symm)
  have hsub1j : subsetMask (J &&& 15) (1 ||| (1 <<< j)) = true := by
    rw [subsetMask_iff]; intro z hz
    have hz15 : z < 4 := by
      rw [memBit_and, Bool.and_eq_true] at hz
      have hz' := hz.2
      rw [show (15 : Nat) = (1 <<< 4) - 1 from by decide,
        memBit_two_pow_sub_one_local, decide_eq_true_eq] at hz'
      exact hz'
    have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
    rcases hz_cases with rfl | rfl | rfl | rfl
    · rw [memBit_or, show memBit 0 1 = true from by decide]; rfl
    · by_cases hzj : 1 = j
      · subst hzj; rw [memBit_or, memBit_one_shiftLeft]; simp
      · have hf := hno 1 (by simp) hzj; rw [hf] at hz; cases hz
    · by_cases hzj : 2 = j
      · subst hzj; rw [memBit_or, memBit_one_shiftLeft]; simp
      · have hf := hno 2 (by simp) hzj; rw [hf] at hz; cases hz
    · by_cases hzj : 3 = j
      · subst hzj; rw [memBit_or, memBit_one_shiftLeft]; simp
      · have hf := hno 3 (by simp) hzj; rw [hf] at hz; cases hz
  have hpos : 1 ≤ maskCard (J &&& 15) := maskCard_pos_iff.mpr fun h0 => by
    rw [h0, memBit_zero] at hj15; cases hj15
  by_cases hc1 : maskCard (J &&& 15) = 1
  · apply Or.inl; refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
      (by rw [maskCard_one_shiftLeft, hc1])).symm
    rw [memBit_one_shiftLeft] at hz; have hzj : z = j := beq_iff_eq.mp hz; subst hzj; exact hj15
  · apply Or.inr
    have hcard_1j : maskCard (1 ||| (1 <<< j)) = 2 := by
      simp at hj; rcases hj with rfl | rfl | rfl <;> decide
    exact eq_of_subset_of_maskCard_eq hsub1j (by omega)

private theorem k4_n19b_inj_simple (w : CanonicalP4Witness) (hm : w.mode ≠ .K_eq_3)
    (q j : Nat) (hj4 : j < 4) (hqK : subsetMask q 15 = true)
    (hcodim3 : maskCard (sdiffMask 15 q) ≥ 3)
    (htgt_1 : 1 ≤ maskCard (sdiffMask 15 (q ||| (1 <<< j))))
    (htgt_2 : maskCard (sdiffMask 15 (q ||| (1 <<< j))) ≤ 2)
    (hji_tr : ∀ J, isJI w.F' J = true → memBit j J = true →
      (J &&& 15) = (1 <<< j) ∨ (J &&& 15) = (q ||| (1 <<< j))) :
    (fiberTrace w.F' (critMask w.F' w.t) q).length ≤
    (fiberTrace w.F' (critMask w.F' w.t) (q ||| (1 <<< j))).length := by
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  have hK15 : K = 15 := by
    dsimp only [K]; rw [w.hK']
    cases hw : w.mode <;> simp [hw] at hm <;> rfl
  let B := fiberTrace w.F' K q
  by_cases hge2 : B.length ≥ 2
  · have hH2 := (lem_full_top_fiber_h2 w.hF' w.hlen' w.hle' (subsetMask_refl K)
      (by rw [hK15]; exact hqK) (by rw [hK15]; exact hcodim3)).1
    have hB_nd := fiberTrace_nodup w.hF'.1.1.1 K q
    have hB_uc := fiberTrace_unionClosed w.hF'.1.1.2.2.2 K q
    obtain ⟨hM_mem, _, _, hrep, hdisj⟩ := h2_disjoint_diffs B hB_nd hB_uc hH2 hge2
    let M := unionAll B
    let rest := B.filter (· != M)
    let rep : Nat → Nat := fun A => (maskElems (sdiffMask M A)).headD 0
    have hjK : memBit j K = true := by
      rw [hK15]; change Nat.testBit 15 j = true
      match j with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
    have hR_ge1 : maskCard R ≥ 1 := by
      have hr := (p4_r_bounds w).1
      have hRc := p4_R_card w
      cases hw : w.mode
      · rw [hw] at hm; exact False.elim (hm rfl)
      · simp [hw] at hr hRc; change maskCard R = w.n - 4 at hRc; omega
      · simp [hw] at hr hRc; change maskCard R = w.n - 4 at hRc; omega
    obtain ⟨u0, hu0⟩ := bits_ge1_local hR_ge1
    have hB_subR : ∀ X ∈ B, subsetMask X R = true :=
      fun X hX => fiberTrace_subset_R rfl (fun A hA => subset_unionAll hA) hX
    have hJ_of_u : ∀ u, memBit u R = true →
        ∃ J ∈ w.F', memBit u J = false ∧ (q ||| (J &&& K)) = (q ||| (1 <<< j)) := by
      intro u huR
      obtain ⟨J, hJF, hJji, huJ, hjJ⟩ := exists_ji_avoiding_hitting w huR hjK
      have hor := hji_tr J hJji hjJ
      rw [← hK15] at hor
      refine ⟨J, hJF, huJ, ?_⟩
      rcases hor with h | h
      · rw [h]
      · rw [h]; apply mask_ext.mp; intro z; simp only [memBit_or]
        cases memBit z q <;> cases memBit z (1 <<< j) <;> rfl
    let uOf : Nat → Nat := fun X => if X ∈ rest then rep X else u0
    have huOf_R : ∀ X, memBit (uOf X) R = true := fun X => by
      dsimp only [uOf]
      by_cases hr : X ∈ rest
      · simp only [hr, ↓reduceIte]; exact memBit_of_subsetMask (hB_subR M hM_mem) (hrep X hr).1
      · simp [hr, hu0]
    let pickJ : Nat → Nat := fun X => Classical.choose (hJ_of_u (uOf X) (huOf_R X))
    let f : Nat → Nat := fun X => X ||| sdiffMask (pickJ X) K
    have hf_img : ∀ X ∈ B, f X ∈ fiberTrace w.F' K (q ||| (1 <<< j)) := by
      intro X hX
      have hspec := Classical.choose_spec (hJ_of_u (uOf X) (huOf_R X))
      have hX_orig : ∃ A ∈ w.F', (A &&& K) = q ∧ sdiffMask A K = X := by
        unfold B fiberTrace at hX; rw [List.mem_map] at hX
        rcases hX with ⟨A, hA, rfl⟩
        have hA' := List.mem_filter.mp hA
        exact ⟨A, hA'.1, beq_iff_eq.mp hA'.2, rfl⟩
      rcases hX_orig with ⟨A, hAF, hAK, rfl⟩
      let J := pickJ (sdiffMask A K)
      have hAJF := w.hF'.1.1.2.2.2 A hAF J hspec.1
      have hAJK : ((A ||| J) &&& K) = (q ||| (1 <<< j)) := by
        dsimp only [J]
        rw [and_or_distrib_right_mask, hAK, hspec.2.2]
      have hsd_or : sdiffMask (A ||| J) K = sdiffMask A K ||| sdiffMask J K :=
        sdiff_or_distrib_mask A J K
      change (sdiffMask A K ||| sdiffMask J K) ∈ fiberTrace w.F' K (q ||| (1 <<< j))
      rw [← hsd_or]
      exact List.mem_map.mpr ⟨A ||| J, List.mem_filter.mpr ⟨hAJF, beq_iff_eq.mpr hAJK⟩, rfl⟩
    have hf_av : ∀ X ∈ rest, memBit (rep X) (f X) = false := by
      intro X hXr
      have hu_eq : uOf X = rep X := by simp [uOf, hXr]
      have hspec := Classical.choose_spec (hJ_of_u (uOf X) (huOf_R X))
      have huJ : memBit (rep X) (pickJ X) = false := by
        change memBit (rep X) (Classical.choose _) = false
        rw [← hu_eq]; exact hspec.2.1
      dsimp only [f]
      rw [memBit_or, (hrep X hXr).2, memBit_sdiffMask, huJ]
      rfl
    have hf_inj : ∀ X1 ∈ B, ∀ X2 ∈ B, f X1 = f X2 → X1 = X2 := by
      intro X1 h1 X2 h2 heqf
      exact Classical.byContradiction fun hne => by
        by_cases hr1 : X1 ∈ rest
        · have h1av := hf_av X1 hr1
          have h1in2 : memBit (rep X1) X2 = true := by
            by_cases hr2 : X2 ∈ rest
            · exact hdisj X1 hr1 X2 hr2 hne
            · have hX2M : X2 = M := Classical.byContradiction fun hneM =>
                hr2 (List.mem_filter.mpr ⟨h2, bne_iff_ne.mpr hneM⟩)
              rw [hX2M]; exact (hrep X1 hr1).1
          have h1inf : memBit (rep X1) (f X2) = true := by
            dsimp only [f]; rw [memBit_or, h1in2]; rfl
          rw [← heqf, h1av] at h1inf; cases h1inf
        · have hX1M : X1 = M := Classical.byContradiction fun hneM =>
            hr1 (List.mem_filter.mpr ⟨h1, bne_iff_ne.mpr hneM⟩)
          have hr2 : X2 ∈ rest := Classical.byContradiction fun h => by
            have hX2M : X2 = M := Classical.byContradiction fun hneM =>
              h (List.mem_filter.mpr ⟨h2, bne_iff_ne.mpr hneM⟩)
            exact hne (hX1M.trans hX2M.symm)
          have h2av := hf_av X2 hr2
          have h2in1 : memBit (rep X2) X1 = true := by rw [hX1M]; exact (hrep X2 hr2).1
          have h2inf : memBit (rep X2) (f X1) = true := by
            dsimp only [f]; rw [memBit_or, h2in1]; rfl
          rw [heqf, h2av] at h2inf; cases h2inf
    exact card_le_of_injOn f hB_nd hf_img hf_inj
  · have hle1 : B.length ≤ 1 := by omega
    have htgt_sub : subsetMask (q ||| (1 <<< j)) K = true := by
      rw [hK15, or_subsetMask_iff]
      refine ⟨hqK, subsetMask_iff.mpr fun z hz => ?_⟩
      rw [memBit_one_shiftLeft] at hz
      have hzj : z = j := beq_iff_eq.mp hz
      rw [hzj]
      change Nat.testBit 15 j = true
      match j with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
    have htgt := lem_full_top_coatom_mem w.hF' w.hlen' w.hle' (subsetMask_refl K) htgt_sub
      (by rw [hK15]; exact htgt_1) (by rw [hK15]; exact htgt_2)
    dsimp only [B, K] at hle1 htgt
    omega

private theorem k4_star_n19b_leaf (w : CanonicalP4Witness) (hstar : w.mode = .K4_Star)
    (aBit bBit cBit : Nat) (ha : aBit ∈ [1, 2, 3]) (hb : bBit ∈ [1, 2, 3]) (hc : cBit ∈ [1, 2, 3])
    (hab : aBit ≠ bBit) (hac : aBit ≠ cBit) (hbc : bBit ≠ cBit) :
    let K := critMask w.F' w.t
    let a := 1 <<< aBit
    let b := 1 <<< bBit
    (fiberTrace w.F' K a).length + 1 ≤
    (fiberTrace w.F' K (a ||| b)).length + (fiberTrace w.F' K (1 ||| a ||| b)).length := by
  intro K a b
  let R := sdiffMask (unionAll w.F') K
  have hK15 : K = 15 := by dsimp only [K]; rw [w.hK', hstar]; rfl
  have hbit15 : ∀ k ∈ [0, 1, 2, 3], memBit k 15 = true := fun k hk => by
    rcases List.mem_cons.mp hk with rfl | hk; · decide
    rcases List.mem_cons.mp hk with rfl | hk; · decide
    rcases List.mem_cons.mp hk with rfl | hk; · decide
    simp at hk; subst hk; decide
  have haK : subsetMask a K = true := by
    rw [hK15]; apply subsetMask_iff.mpr; intro z hz
    rw [memBit_one_shiftLeft] at hz
    have hza : z = aBit := beq_iff_eq.mp hz
    rw [hza]
    exact hbit15 aBit (by simp at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have hbK : subsetMask b K = true := by
    rw [hK15]; apply subsetMask_iff.mpr; intro z hz
    rw [memBit_one_shiftLeft] at hz
    have hzb : z = bBit := beq_iff_eq.mp hz
    rw [hzb]
    exact hbit15 bBit (by simp at hb; rcases hb with rfl | rfl | rfl <;> simp)
  have hcK : memBit cBit K = true := by
    rw [hK15]; exact hbit15 cBit (by simp at hc; rcases hc with rfl | rfl | rfl <;> simp)
  have hab_sub : subsetMask (a ||| b) K = true := or_subsetMask_iff.mpr ⟨haK, hbK⟩
  have h1ab_sub : subsetMask (1 ||| a ||| b) K = true :=
    or_subsetMask_iff.mpr ⟨or_subsetMask_iff.mpr ⟨by rw [hK15]; decide, haK⟩, hbK⟩
  have hcard_ab : maskCard (sdiffMask 15 (a ||| b)) = 2 := by
    simp at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact False.elim (hab rfl) | decide
  have hcard_1ab : maskCard (sdiffMask 15 (1 ||| a ||| b)) = 1 := by
    simp at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact False.elim (hab rfl) | decide
  have hge1_ab : 1 ≤ (fiberTrace w.F' K (a ||| b)).length :=
    lem_full_top_coatom_mem w.hF' w.hlen' w.hle' (subsetMask_refl K) hab_sub
      (by rw [hK15, hcard_ab]; omega) (by rw [hK15, hcard_ab]; omega)
  have hge1_1ab : 1 ≤ (fiberTrace w.F' K (1 ||| a ||| b)).length :=
    lem_full_top_coatom_mem w.hF' w.hlen' w.hle' (subsetMask_refl K) h1ab_sub
      (by rw [hK15, hcard_1ab]; omega) (by rw [hK15, hcard_1ab]; omega)
  let B := fiberTrace w.F' K a
  by_cases hge2 : B.length ≥ 2
  · have hcard_a : maskCard (sdiffMask 15 a) = 3 := by
      simp at ha; rcases ha with rfl | rfl | rfl <;> decide
    have hH2 := (lem_full_top_fiber_h2 w.hF' w.hlen' w.hle' (subsetMask_refl K)
      haK (by rw [hK15, hcard_a]; omega)).1
    have hB_nd := fiberTrace_nodup w.hF'.1.1.1 K a
    have hB_uc := fiberTrace_unionClosed w.hF'.1.1.2.2.2 K a
    obtain ⟨hM_mem, _, _, hrep, hdisj⟩ := h2_disjoint_diffs B hB_nd hB_uc hH2 hge2
    let M := unionAll B
    let rest := B.filter (· != M)
    let rep : Nat → Nat := fun A => (maskElems (sdiffMask M A)).headD 0
    have hR_ge1 : maskCard R ≥ 1 := by
      have hr := (p4_r_bounds w).1
      have hRc := p4_R_card w
      simp [hstar] at hr hRc
      change maskCard R = w.n - 4 at hRc
      omega
    have hB_subR : ∀ X ∈ B, subsetMask X R = true :=
      fun X hX => fiberTrace_subset_R rfl (fun A hA => subset_unionAll hA) hX
    have hc_eq_1ab : (15 ^^^ (1 <<< cBit)) = (1 ||| a ||| b) := by
      simp at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        first | exact False.elim (hab rfl) | exact False.elim (hac rfl) | exact False.elim (hbc rfl) | decide
    have hR_in_1ab : R ∈ fiberTrace w.F' K (1 ||| a ||| b) := by
      have hC_eq := thm_critical_coatom w.hF' w.hlen' w.hle' hcK
      have ht9 := lem_min5_t_ge_9 w.hF' w.hlen'
      have hlenF := w.hlen'
      have hC_mem : maxAvoid w.F' cBit ∈ w.F' :=
        maxAvoid_mem w.hF'.1.1.2.2.2 (by have := w.hle' cBit; omega)
      have hCK : (maxAvoid w.F' cBit &&& K) = (1 ||| a ||| b) := by
        rw [hC_eq, ← hc_eq_1ab, hK15]
        apply mask_ext.mp; intro z
        rw [memBit_and, memBit_sdiffMask]
        cases hz15 : memBit z 15 with
        | false =>
          have hxor : memBit z (15 ^^^ (1 <<< cBit)) = false := by
            rw [memBit, Nat.testBit_xor, show (15 : Nat).testBit z = false from hz15]
            have h1 : (1 <<< cBit).testBit z = false := by
              change memBit z (1 <<< cBit) = false
              rw [memBit_one_shiftLeft]
              cases hzc : (z == cBit) with
              | false => rfl
              | true =>
                rw [beq_iff_eq.mp hzc] at hz15
                have hzK' : memBit cBit 15 = true := by rw [← hK15]; exact hcK
                rw [hzK'] at hz15; cases hz15
            rw [h1]; rfl
          simp [hxor]
        | true =>
          have hzK' : memBit z K = true := by rw [hK15]; exact hz15
          have hzU1 : memBit z (unionAll w.F') = true :=
            memBit_of_subsetMask (critMask_sub_unionAll w.F' w.t) hzK'
          rw [memBit_one_shiftLeft]
          have hxor : memBit z (15 ^^^ (1 <<< cBit)) = !(z == cBit) := by
            rw [memBit, Nat.testBit_xor, show (15 : Nat).testBit z = true from hz15]
            have h1t : (1 <<< cBit).testBit z = (z == cBit) := by
              change memBit z (1 <<< cBit) = (z == cBit); exact memBit_one_shiftLeft cBit z
            rw [h1t]; cases (z == cBit) <;> rfl
          simp [hzU1, hxor]
      have hsd : sdiffMask (maxAvoid w.F' cBit) K = R := by
        rw [hC_eq]
        apply mask_ext.mp; intro z
        simp only [R, memBit_sdiffMask, memBit_one_shiftLeft]
        cases hzK : memBit z K with
        | false =>
          have hzc : (z == cBit) = false := by
            cases hb' : (z == cBit) with
            | false => rfl
            | true => rw [beq_iff_eq.mp hb'] at hzK; rw [hcK] at hzK; cases hzK
          simp [hzc]
        | true => simp
      rw [← hsd]
      exact List.mem_map.mpr ⟨maxAvoid w.F' cBit,
        List.mem_filter.mpr ⟨hC_mem, beq_iff_eq.mpr hCK⟩, rfl⟩
    let F1ab := fiberTrace w.F' K (1 ||| a ||| b)
    let F1ab' := F1ab.filter (· != R)
    have hF1ab'_len : F1ab'.length + 1 = F1ab.length := by
      have hsp := length_filter_add_not F1ab (· == R)
      have hsing := nodup_filter_eq_singleton_local (fiberTrace_nodup w.hF'.1.1.1 K (1 ||| a ||| b))
        hR_in_1ab (· == R) (fun y => by simp)
      rw [hsing, List.length_singleton] at hsp
      have heq : F1ab.filter (fun x => !(x == R)) = F1ab' := List.filter_congr fun _ _ => rfl
      rw [heq] at hsp; omega
    have h0K : memBit 0 K = true := by rw [hK15]; decide
    have hc0_ne : (0 : Nat) ≠ cBit := by simp at hc; omega
    have hT1c_eq := thm_all_pairs_full_top w.hF' w.hlen' w.hle' h0K hcK hc0_ne
    have hT1c_mem : sdiffMask (unionAll w.F') ((1 <<< 0) ||| (1 <<< cBit)) ∈ w.F' := by
      rw [← hT1c_eq]
      have h := (topAvoidPair_mem w.hF' w.hlen' w.hle'
        ((memBit_critMask_iff w.F' w.t 0).mp h0K).1 ((memBit_critMask_iff w.F' w.t cBit).mp hcK).1
        ((memBit_critMask_iff w.F' w.t 0).mp h0K).2 ((memBit_critMask_iff w.F' w.t cBit).mp hcK).2
        hc0_ne).1
      exact (List.mem_filter.mp h).1
    have hb_T1c : memBit bBit (sdiffMask (unionAll w.F') ((1 <<< 0) ||| (1 <<< cBit))) = true := by
      rw [memBit_sdiffMask, Bool.and_eq_true]
      have hbK15 : memBit bBit K = true := by
        rw [hK15]; exact hbit15 bBit (by simp at hb; rcases hb with rfl | rfl | rfl <;> simp)
      have hbU := ((memBit_critMask_iff w.F' w.t bBit).mp hbK15).1
      refine ⟨hbU, ?_⟩
      rw [memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
      simp at hb; have : bBit ≠ 0 := by omega
      simp [this, hbc]
    obtain ⟨Jb, hJbF, hJbji, hJb_sub, hbJb⟩ := exists_ji_hitting_sub hT1c_mem hb_T1c
    have hJbK : (Jb &&& K) = b := by
      have hJst := w.hStar hstar Jb hJbji
      have hsub15 : subsetMask (Jb &&& 15) (a ||| b) = true := by
        rw [subsetMask_iff]; intro z hz
        rw [memBit_and, Bool.and_eq_true] at hz
        have hzT := memBit_of_subsetMask hJb_sub hz.1
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, Bool.and_eq_true] at hzT
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hzT
        have hz15 : memBit z 15 = true := hz.2
        have h15_eq : (15 : Nat) = (1 <<< 0) ||| (1 <<< cBit) ||| (a ||| b) := by
          simp at ha hb hc
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
            first | exact False.elim (hab rfl) | exact False.elim (hac rfl) | exact False.elim (hbc rfl) | decide
        rw [h15_eq, memBit_or, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hz15
        change (z == 0 || (z == cBit)) || memBit z (a ||| b) = true at hz15
        cases hzab : memBit z (a ||| b)
        · simp [hzab, hzT.2.1, hzT.2.2] at hz15
        · rfl
      have hne_ab : (Jb &&& 15) ≠ a ||| b := by
        dsimp only [a, b]
        simp at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact False.elim (hab rfl) | exact hJst.1 | exact hJst.2.1 | exact hJst.2.2
      have hcard_lt : maskCard (Jb &&& 15) < maskCard (a ||| b) := by
        have hle := maskCard_le_of_subset hsub15
        have hne_c : maskCard (Jb &&& 15) ≠ maskCard (a ||| b) := fun hce =>
          hne_ab (eq_of_subset_of_maskCard_eq hsub15 hce)
        omega
      have hcard_ab2 : maskCard (a ||| b) = 2 := by
        simp at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact False.elim (hab rfl) | decide
      have hbJK : memBit bBit (Jb &&& 15) = true := by
        rw [memBit_and, hbJb]
        exact hbit15 bBit (by simp at hb; rcases hb with rfl | rfl | rfl <;> simp)
      have hpos : 1 ≤ maskCard (Jb &&& 15) := maskCard_pos_iff.mpr fun h0 => by
        rw [h0, memBit_zero] at hbJK; cases hbJK
      rw [hK15]
      refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
        (by rw [maskCard_one_shiftLeft]; omega)).symm
      rw [memBit_one_shiftLeft] at hz; have hzb : z = bBit := beq_iff_eq.mp hz; subst hzb; exact hbJK
    have hJ_of_u : ∀ u, memBit u R = true →
        ∃ J ∈ w.F', memBit u J = false ∧ ((J &&& K) = b ∨ (J &&& K) = (1 ||| b)) := by
      intro u huR
      have hbK' : memBit bBit K = true := by
        rw [hK15]; exact hbit15 bBit (by simp at hb; rcases hb with rfl | rfl | rfl <;> simp)
      obtain ⟨J, hJF, hJji, huJ, hbJ⟩ := exists_ji_avoiding_hitting w huR hbK'
      have hor := k4_star_ji_leaf_or w hstar hb hJji hbJ
      rw [← hK15] at hor
      exact ⟨J, hJF, huJ, hor⟩
    let pickJ : Nat → Nat := fun X =>
      if hr : X ∈ rest then
        Classical.choose (hJ_of_u (rep X) (memBit_of_subsetMask (hB_subR M hM_mem) (hrep X hr).1))
      else Jb
    let f : Nat → Nat := fun X => X ||| sdiffMask (pickJ X) K
    let T := fiberTrace w.F' K (a ||| b) ++ F1ab'
    have hf_img : ∀ X ∈ B, f X ∈ T := by
      intro X hX
      have hX_orig : ∃ A ∈ w.F', (A &&& K) = a ∧ sdiffMask A K = X := by
        unfold B fiberTrace at hX; rw [List.mem_map] at hX
        rcases hX with ⟨A, hA, rfl⟩
        have hA' := List.mem_filter.mp hA
        exact ⟨A, hA'.1, beq_iff_eq.mp hA'.2, rfl⟩
      rcases hX_orig with ⟨A, hAF, hAK, rfl⟩
      by_cases hr : sdiffMask A K ∈ rest
      · have hspec := Classical.choose_spec
          (hJ_of_u (rep (sdiffMask A K)) (memBit_of_subsetMask (hB_subR M hM_mem) (hrep _ hr).1))
        have hpi : pickJ (sdiffMask A K) = Classical.choose
            (hJ_of_u (rep (sdiffMask A K)) (memBit_of_subsetMask (hB_subR M hM_mem) (hrep _ hr).1)) := by
          simp [pickJ, hr]
        let J := pickJ (sdiffMask A K)
        have hJF : J ∈ w.F' := by dsimp only [J]; rw [hpi]; exact hspec.1
        have huJ : memBit (rep (sdiffMask A K)) J = false := by dsimp only [J]; rw [hpi]; exact hspec.2.1
        have hJK_or : (J &&& K) = b ∨ (J &&& K) = (1 ||| b) := by dsimp only [J]; rw [hpi]; exact hspec.2.2
        have hAJF := w.hF'.1.1.2.2.2 A hAF J hJF
        have hf_ne_R : f (sdiffMask A K) ≠ R := by
          intro heq
          have hinR : memBit (rep (sdiffMask A K)) R = true :=
            memBit_of_subsetMask (hB_subR M hM_mem) (hrep _ hr).1
          have hav : memBit (rep (sdiffMask A K)) (f (sdiffMask A K)) = false := by
            dsimp only [f]; rw [memBit_or, (hrep _ hr).2, memBit_sdiffMask, huJ]; rfl
          rw [heq, hinR] at hav; cases hav
        rcases hJK_or with hJb' | hJ1b'
        · have hAJK : ((A ||| J) &&& K) = (a ||| b) := by
            rw [and_or_distrib_right_mask, hAK, hJb']
          apply List.mem_append.mpr; apply Or.inl
          change (sdiffMask A K ||| sdiffMask J K) ∈ fiberTrace w.F' K (a ||| b)
          rw [← sdiff_or_distrib_mask A J K]
          exact List.mem_map.mpr ⟨A ||| J, List.mem_filter.mpr ⟨hAJF, beq_iff_eq.mpr hAJK⟩, rfl⟩
        · have hAJK : ((A ||| J) &&& K) = (1 ||| a ||| b) := by
            have hassoc : (a ||| (1 ||| b)) = (1 ||| a ||| b) := by
              apply mask_ext.mp; intro z; simp [memBit_or]
              cases memBit z a <;> cases memBit z b <;> cases memBit z 1 <;> rfl
            rw [and_or_distrib_right_mask, hAK, hJ1b', hassoc]
          apply List.mem_append.mpr; apply Or.inr
          refine List.mem_filter.mpr ⟨?_, bne_iff_ne.mpr hf_ne_R⟩
          change (sdiffMask A K ||| sdiffMask J K) ∈ fiberTrace w.F' K (1 ||| a ||| b)
          rw [← sdiff_or_distrib_mask A J K]
          exact List.mem_map.mpr ⟨A ||| J, List.mem_filter.mpr ⟨hAJF, beq_iff_eq.mpr hAJK⟩, rfl⟩
      · have hpi : pickJ (sdiffMask A K) = Jb := by simp [pickJ, hr]
        have hAJF := w.hF'.1.1.2.2.2 A hAF Jb hJbF
        have hAJK : ((A ||| Jb) &&& K) = (a ||| b) := by
          rw [and_or_distrib_right_mask, hAK, hJbK]
        apply List.mem_append.mpr; apply Or.inl
        change (sdiffMask A K ||| sdiffMask (pickJ (sdiffMask A K)) K) ∈ fiberTrace w.F' K (a ||| b)
        rw [hpi, ← sdiff_or_distrib_mask A Jb K]
        exact List.mem_map.mpr ⟨A ||| Jb, List.mem_filter.mpr ⟨hAJF, beq_iff_eq.mpr hAJK⟩, rfl⟩
    have hf_av : ∀ X, (hr : X ∈ rest) → memBit (rep X) (f X) = false := by
      intro X hr
      have hspec := Classical.choose_spec
        (hJ_of_u (rep X) (memBit_of_subsetMask (hB_subR M hM_mem) (hrep X hr).1))
      have hpi : pickJ X = Classical.choose
          (hJ_of_u (rep X) (memBit_of_subsetMask (hB_subR M hM_mem) (hrep X hr).1)) := by
        simp [pickJ, hr]
      dsimp only [f]
      rw [memBit_or, (hrep X hr).2, memBit_sdiffMask, hpi, hspec.2.1]
      rfl
    have hf_inj : ∀ X1 ∈ B, ∀ X2 ∈ B, f X1 = f X2 → X1 = X2 := by
      intro X1 h1 X2 h2 heqf
      exact Classical.byContradiction fun hne => by
        by_cases hr1 : X1 ∈ rest
        · have h1av := hf_av X1 hr1
          have h1in2 : memBit (rep X1) X2 = true := by
            by_cases hr2 : X2 ∈ rest
            · exact hdisj X1 hr1 X2 hr2 hne
            · have hX2M : X2 = M := Classical.byContradiction fun hneM =>
                hr2 (List.mem_filter.mpr ⟨h2, bne_iff_ne.mpr hneM⟩)
              rw [hX2M]; exact (hrep X1 hr1).1
          have h1inf : memBit (rep X1) (f X2) = true := by
            dsimp only [f]; rw [memBit_or, h1in2]; rfl
          rw [← heqf, h1av] at h1inf; cases h1inf
        · have hX1M : X1 = M := Classical.byContradiction fun hneM =>
            hr1 (List.mem_filter.mpr ⟨h1, bne_iff_ne.mpr hneM⟩)
          have hr2 : X2 ∈ rest := Classical.byContradiction fun h => by
            have hX2M : X2 = M := Classical.byContradiction fun hneM =>
              h (List.mem_filter.mpr ⟨h2, bne_iff_ne.mpr hneM⟩)
            exact hne (hX1M.trans hX2M.symm)
          have h2av := hf_av X2 hr2
          have h2in1 : memBit (rep X2) X1 = true := by rw [hX1M]; exact (hrep X2 hr2).1
          have h2inf : memBit (rep X2) (f X1) = true := by
            dsimp only [f]; rw [memBit_or, h2in1]; rfl
          rw [heqf, h2av] at h2inf; cases h2inf
    have hcard := card_le_of_injOn f hB_nd hf_img hf_inj
    rw [List.length_append] at hcard
    dsimp only [B, F1ab] at hcard hF1ab'_len ⊢
    omega
  · dsimp only [B] at hge2; omega

theorem lem_p4_k4_n20a_and_n19b (w : CanonicalP4Witness) (hm : w.mode ≠ .K_eq_3) :
    let K := critMask w.F' w.t
    let r := w.n - 4
    let zf := fun p => (fiberTrace w.F' K p).length
    (∀ i < 4, ∀ j < 4, i < j →
      Int.ofNat (zf ((1 <<< i) ||| (1 <<< j))) - Int.ofNat (zf (1 <<< i)) - Int.ofNat (zf (1 <<< j)) ≥
        -Int.ofNat r - 1) ∧
    (w.mode = .K4_Triangle → ∀ q ∈ [1, 2, 4], zf q ≤ zf (q ||| 8)) ∧
    (w.mode = .K4_Star →
      (∀ q ∈ [2, 4, 8], zf 1 ≤ zf (1 ||| q)) ∧
      (∀ a ∈ [2, 4, 8], ∀ b ∈ [2, 4, 8], a ≠ b →
        zf a + 1 ≤ zf (a ||| b) + zf (1 ||| a ||| b))) := by
  intro K r zf
  have hK15 : K = 15 := by
    dsimp only [K]; rw [w.hK']
    cases hw : w.mode <;> simp [hw] at hm <;> rfl
  have hR_card : maskCard (sdiffMask (unionAll w.F') K) = r := by
    have := p4_R_card w
    dsimp only [r]
    cases hw : w.mode <;> simp [hw] at hm this <;> exact this
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hiK : subsetMask (1 <<< i) K = true := by
      rw [hK15]; match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
    have hjK : subsetMask (1 <<< j) K = true := by
      rw [hK15]; match j with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
    have hi3 : maskCard (sdiffMask K (1 <<< i)) ≥ 3 := by
      rw [hK15]; match i with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
    have hj3 : maskCard (sdiffMask K (1 <<< j)) ≥ 3 := by
      rw [hK15]; match j with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
    have hne1 : ((1 <<< i) ||| (1 <<< j)) ≠ (1 <<< i) := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (by omega) | decide
    have hne2 : ((1 <<< i) ||| (1 <<< j)) ≠ (1 <<< j) := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (by omega) | decide
    have hn20 := lem_p2_n20a w.hF' w.hlen' w.hle' (subsetMask_refl K) hiK hjK hi3 hj3 hne1 hne2
    rw [hR_card] at hn20
    dsimp only [zf]
    omega
  · intro htri q hq
    have htri_ji : ∀ J, isJI w.F' J = true → memBit 3 J = true →
        (J &&& 15) = (1 <<< 3) ∨ (J &&& 15) = (q ||| (1 <<< 3)) := by
      intro J hJji h3J
      have hJwt := k4_ji_wt w (fun h => by rw [htri] at h; cases h) hJji
      have hJst := w.hTri htri J hJji
      have h315 : memBit 3 (J &&& 15) = true := by rw [memBit_and, h3J]; decide
      have hno : ∀ k ∈ [0, 1, 2], memBit k (J &&& 15) = false := by
        intro k hk
        exact Classical.byContradiction fun hkt => by
          have hkt' : memBit k (J &&& 15) = true := by cases h : memBit k (J &&& 15) <;> simp_all
          have hdisj : ((1 <<< k) &&& (1 <<< 3)) = 0 := by
            apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
            have hk3 : k ≠ 3 := by simp at hk; rcases hk with rfl | rfl | rfl <;> decide
            by_cases hz : z = k <;> simp [hz, hk3]
          have hsub : subsetMask ((1 <<< k) ||| (1 <<< 3)) (J &&& 15) = true :=
            or_subsetMask_iff.mpr
              ⟨subsetMask_iff.mpr fun z hz => by
                rw [memBit_one_shiftLeft] at hz; have hzk : z = k := beq_iff_eq.mp hz; rw [hzk]; exact hkt',
               subsetMask_iff.mpr fun z hz => by
                rw [memBit_one_shiftLeft] at hz; have hz3 : z = 3 := beq_iff_eq.mp hz; rw [hz3]; exact h315⟩
          have hc2 := maskCard_le_of_subset hsub
          rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hc2
          have heq := eq_of_subset_of_maskCard_eq hsub
            (by rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft]; omega)
          simp at hk; rcases hk with rfl | rfl | rfl
          · rw [show (1 <<< 0 ||| 1 <<< 3) = 9 from by decide] at heq; exact hJst.1 heq.symm
          · rw [show (1 <<< 1 ||| 1 <<< 3) = 10 from by decide] at heq; exact hJst.2.1 heq.symm
          · rw [show (1 <<< 2 ||| 1 <<< 3) = 12 from by decide] at heq; exact hJst.2.2 heq.symm
      have heq8 : (J &&& 15) = 1 <<< 3 := by
        apply mask_ext.mp; intro z
        by_cases hz4 : z ≥ 4
        · have hz15 : memBit z 15 = false := by
            rw [show (15 : Nat) = (1 <<< 4) - 1 from by decide, memBit_two_pow_sub_one_local]
            simp; omega
          have hz8 : memBit z (1 <<< 3) = false := by rw [memBit_one_shiftLeft]; simp; omega
          rw [memBit_and, hz15, Bool.and_false, hz8]
        · have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
          rcases hz_cases with rfl | rfl | rfl | rfl
          · rw [hno 0 (by simp)]; decide
          · rw [hno 1 (by simp)]; decide
          · rw [hno 2 (by simp)]; decide
          · rw [h315]; decide
      exact Or.inl heq8
    rw [show (8 : Nat) = 1 <<< 3 from by decide]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact k4_n19b_inj_simple w hm 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) htri_ji
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact k4_n19b_inj_simple w hm 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) htri_ji
      · simp at hq; subst hq
        exact k4_n19b_inj_simple w hm 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) htri_ji
  · intro hstar
    refine ⟨?_, ?_⟩
    · intro q hq
      have hstar_ji : ∀ j, j ∈ [1, 2, 3] → ∀ J, isJI w.F' J = true → memBit j J = true →
          (J &&& 15) = (1 <<< j) ∨ (J &&& 15) = (1 ||| (1 <<< j)) :=
        fun _ hj _ hJji hjJ => k4_star_ji_leaf_or w hstar hj hJji hjJ
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [show (2 : Nat) = 1 <<< 1 from by decide]
        exact k4_n19b_inj_simple w hm 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (hstar_ji 1 (by simp))
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [show (4 : Nat) = 1 <<< 2 from by decide]
          exact k4_n19b_inj_simple w hm 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
            (hstar_ji 2 (by simp))
        · simp at hq; subst hq
          rw [show (8 : Nat) = 1 <<< 3 from by decide]
          exact k4_n19b_inj_simple w hm 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
            (hstar_ji 3 (by simp))
    · intro a ha b hb hab
      have hleaf : ∀ aBit bBit cBit : Nat, aBit ∈ [1, 2, 3] → bBit ∈ [1, 2, 3] → cBit ∈ [1, 2, 3] →
          aBit ≠ bBit → aBit ≠ cBit → bBit ≠ cBit →
          (fiberTrace w.F' K (1 <<< aBit)).length + 1 ≤
          (fiberTrace w.F' K ((1 <<< aBit) ||| (1 <<< bBit))).length +
          (fiberTrace w.F' K (1 ||| (1 <<< aBit) ||| (1 <<< bBit))).length :=
        fun aBit bBit cBit ha' hb' hc' hab' hac' hbc' =>
          k4_star_n19b_leaf w hstar aBit bBit cBit ha' hb' hc' hab' hac' hbc'
      simp at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · exact hleaf 1 2 3 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      · exact hleaf 1 3 2 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      · exact hleaf 2 1 3 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      · exact False.elim (hab rfl)
      · exact hleaf 2 3 1 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      · exact hleaf 3 1 2 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      · exact hleaf 3 2 1 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      · exact False.elim (hab rfl)

end FranklHeight5
