import FranklHeight5.TianContract
import FranklHeight5.Pillar3
import FranklHeight5.Pillar4

/-!
# Intersection-Closed Fibers, Height-2/3 Avoidance Bounds, Private-Pair Witness, and N35b

Self-contained bridge for Boolean fiber analysis over a critical subset `K` and residual universe
`R = sdiffMask (unionAll F) K` (`r = maskCard R`):
- `fiberTrace` & `barFamily` with height reversal and `IntersectionClosed`
- Global avoidance double counting (`global_avoid_sum_lb`)
- `H ≤ 2` avoidance upper bound (`lem_h2_avoidance_sum`, `lem_h2_avoidance_free_low` → `lowFiberUb`)
- `H ≤ 3` IC decomposition (`lem_p3_n35a_bound`, `lem_p3_n35a_ic_ub` → `sigmaH3IcUb`)
- `H ≤ 2` `0 ∈ A` bound (`lem_p3_p0_bound` → `barSum A ≤ r`)
-/

namespace FranklHeight5

theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem natCast_add_int (a b : Nat) : (↑(a + b) : Int) = ↑a + ↑b := by omega

theorem natCast_sub_int {a b : Nat} (h : b ≤ a) : (↑(a - b) : Int) = ↑a - ↑b := by omega

theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, int_ofNat_add, ih]
    have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := by simp only [Int.ofNat_eq_natCast]; omega
    rw [h1]; grind

theorem natCast_mul_int (a b : Nat) : (↑(a * b) : Int) = ↑a * ↑b := by
  simp only [← Int.ofNat_eq_natCast]; exact int_ofNat_mul a b

private theorem nodup_filter_eq_singleton {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {x : α} (hx : x ∈ L) (p : α → Bool)
    (hp : ∀ y, p y = true ↔ y = x) : L.filter p = [x] := by
  have hiff : ∀ y, y ∈ L.filter p ↔ y ∈ [x] := fun y => by
    simp only [List.mem_filter, List.mem_singleton]
    exact ⟨fun h => (hp y).mp h.2, fun h => ⟨h ▸ hx, (hp y).mpr h⟩⟩
  cases hf : L.filter p with
  | nil => have := (hiff x).mpr (by simp); simp [hf] at this
  | cons a t =>
    have ha : a = x := List.mem_singleton.mp ((hiff a).mp (by rw [hf]; simp))
    subst ha
    cases t with
    | nil => rfl
    | cons b _ =>
      exfalso
      have hb : b = a := List.mem_singleton.mp ((hiff b).mp (by rw [hf]; simp))
      exact (List.nodup_cons.mp (hf ▸ hnd.filter _)).1 (by simp [hb])

/-! ## Fibers, Complements, and Height Reversal -/

def fiberTrace (F : Family) (K p : Nat) : Family :=
  (F.filter (fun A => (A &&& K) == p)).map (fun A => sdiffMask A K)

def barFamily (R : Nat) (B : Family) : Family :=
  B.map (fun S => sdiffMask R S)

def IntersectionClosed (A : Family) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (x &&& y) ∈ A

def barSum (A : Family) : Nat :=
  (A.map maskCard).sum

def avoidSum (R : Nat) (B : Family) : Nat :=
  (B.map (fun S => maskCard (sdiffMask R S))).sum

theorem avoidSum_eq_barSum (R : Nat) (B : Family) :
    avoidSum R B = barSum (barFamily R B) := by
  unfold avoidSum barSum barFamily
  rw [List.map_map]
  rfl

theorem fiberTrace_subset_R {F : Family} {U K R p : Nat}
    (hRU : R = sdiffMask U K) (hU : ∀ A ∈ F, subsetMask A U = true)
    {S : Nat} (hS : S ∈ fiberTrace F K p) : subsetMask S R = true := by
  unfold fiberTrace at hS
  rw [List.mem_map] at hS
  rcases hS with ⟨A, hA, rfl⟩
  have hA' := List.mem_filter.mp hA
  rw [subsetMask_iff]; intro x hx
  rw [memBit_sdiffMask, Bool.and_eq_true] at hx
  rw [hRU, memBit_sdiffMask, Bool.and_eq_true]
  exact ⟨subsetMask_iff.mp (hU A hA'.1) x hx.1, hx.2⟩

theorem fiberTrace_nodup {F : Family} (hnd : F.Nodup) (K p : Nat) :
    (fiberTrace F K p).Nodup := by
  unfold fiberTrace
  apply nodup_map_of_injOn (hnd.filter _)
  intro A hA B hB heq
  have hAK := beq_iff_eq.mp (List.mem_filter.mp hA).2
  have hBK := beq_iff_eq.mp (List.mem_filter.mp hB).2
  apply mask_ext.mp; intro x
  have hs := congrArg (memBit x) heq
  have hk := congrArg (memBit x) (hAK.trans hBK.symm)
  simp only [memBit_sdiffMask, memBit_and] at hs hk
  cases hK : memBit x K <;> cases hA : memBit x A <;> cases hB : memBit x B <;>
    simp [hK, hA, hB] at hs hk ⊢

theorem fiberTrace_length (F : Family) (K p : Nat) :
    (fiberTrace F K p).length = (F.filter (fun A => (A &&& K) == p)).length := by
  unfold fiberTrace; rw [List.length_map]

theorem fiberTrace_unionClosed {F : Family} (huc : UnionClosed F) (K p : Nat) :
    UnionClosed (fiberTrace F K p) := by
  intro a ha b hb
  unfold fiberTrace at ha hb ⊢
  rw [List.mem_map] at ha hb ⊢
  rcases ha with ⟨A, hA, rfl⟩
  rcases hb with ⟨B, hB, rfl⟩
  have hA' := List.mem_filter.mp hA
  have hB' := List.mem_filter.mp hB
  have hAK := beq_iff_eq.mp hA'.2
  have hBK := beq_iff_eq.mp hB'.2
  refine ⟨A ||| B, List.mem_filter.mpr ⟨huc A hA'.1 B hB'.1, beq_iff_eq.mpr ?_⟩, ?_⟩
  · apply mask_ext.mp; intro z
    have h1 := congrArg (memBit z) hAK
    have h2 := congrArg (memBit z) hBK
    simp only [memBit_and, memBit_or] at h1 h2 ⊢
    cases hza : memBit z A <;> cases hzb : memBit z B <;> cases hzk : memBit z K <;>
      cases hzp : memBit z p <;> simp [hza, hzb, hzk, hzp] at h1 h2 ⊢
  · apply mask_ext.mp; intro z
    simp only [memBit_sdiffMask, memBit_or]
    cases memBit z A <;> cases memBit z B <;> cases memBit z K <;> rfl

theorem sdiffMask_involutive {R S : Nat} (hsub : subsetMask S R = true) :
    sdiffMask R (sdiffMask R S) = S := by
  apply mask_ext.mp; intro z
  have hz := subsetMask_iff.mp hsub z
  simp only [memBit_sdiffMask]
  cases hzS : memBit z S <;> cases hzR : memBit z R <;> simp_all

theorem barFamily_length (R : Nat) (B : Family) : (barFamily R B).length = B.length := by
  unfold barFamily; rw [List.length_map]

theorem barFamily_nodup {R : Nat} {B : Family} (hnd : B.Nodup)
    (hsub : ∀ S ∈ B, subsetMask S R = true) : (barFamily R B).Nodup := by
  unfold barFamily
  apply nodup_map_of_injOn hnd
  intro a ha b hb heq
  have ha' := sdiffMask_involutive (hsub a ha)
  have hb' := sdiffMask_involutive (hsub b hb)
  rw [← ha', ← hb', heq]

theorem barFamily_subset {R : Nat} {B : Family} {D : Nat} (hD : D ∈ barFamily R B) :
    subsetMask D R = true := by
  unfold barFamily at hD
  rw [List.mem_map] at hD
  rcases hD with ⟨S, _, rfl⟩
  exact subsetMask_sdiff_left R S

theorem barFamily_intersectionClosed {R : Nat} {B : Family} (huc : UnionClosed B) :
    IntersectionClosed (barFamily R B) := by
  intro x hx y hy
  unfold barFamily at hx hy ⊢
  rw [List.mem_map] at hx hy ⊢
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨a ||| b, huc a ha b hb, sdiffMask_and_sdiffMask R a b⟩

theorem sdiffMask_subset_iff {R a b : Nat}
    (ha : subsetMask a R = true) :
    subsetMask (sdiffMask R b) (sdiffMask R a) = true ↔ subsetMask a b = true := by
  simp only [subsetMask_iff, memBit_sdiffMask, Bool.and_eq_true]
  constructor
  · intro h z hza
    have hzR := subsetMask_iff.mp ha z hza
    exact Classical.byContradiction fun hzb => by
      simp only [Bool.not_eq_true] at hzb
      have := h z ⟨hzR, by simp [hzb]⟩
      rw [hza] at this; simp at this
  · intro h z ⟨hzR, hzb⟩
    refine ⟨hzR, ?_⟩
    cases hza : memBit z a with
    | false => rfl
    | true => rw [h z hza] at hzb; cases hzb

theorem sdiffMask_strictSubset_iff {R a b : Nat}
    (ha : subsetMask a R = true) (hb : subsetMask b R = true) :
    strictSubsetMask (sdiffMask R b) (sdiffMask R a) = true ↔ strictSubsetMask a b = true := by
  rw [strictSubsetMask_iff, strictSubsetMask_iff, sdiffMask_subset_iff ha]
  constructor
  · rintro ⟨hne, hsub⟩
    exact ⟨fun heq => hne (by rw [heq]), hsub⟩
  · rintro ⟨hne, hsub⟩
    refine ⟨fun heq => hne ?_, hsub⟩
    have h1 := congrArg (sdiffMask R) heq
    rw [sdiffMask_involutive hb, sdiffMask_involutive ha] at h1
    exact h1.symm

private theorem strictChain_snoc : ∀ {L : List Nat}, StrictChain L →
    ∀ {pre : List Nat} {x y : Nat}, L = pre ++ [x] → strictSubsetMask x y = true →
      StrictChain (pre ++ [x, y]) := by
  intro L hL
  induction hL with
  | nil => intro pre x y h; cases pre <;> cases h
  | singleton a =>
    intro pre x y h hxy
    cases pre with
    | nil => simp at h; subst h; exact StrictChain.cons hxy (StrictChain.singleton y)
    | cons _ _ => simp at h
  | @cons a b t hab _ ih =>
    intro pre x y h hxy
    cases pre with
    | nil => simp at h
    | cons u v =>
      cases v with
      | nil =>
        cases t with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, hbx, _⟩
          rw [← hbx] at hxy ⊢
          exact StrictChain.cons hab (StrictChain.cons hxy (StrictChain.singleton y))
        | cons _ _ => simp at h
      | cons u2 v2 =>
        rw [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, ht⟩
        have hbu2 : b = u2 := by
          rw [List.cons_append, List.cons.injEq] at ht
          exact ht.1
        have h1 := ih ht hxy
        rw [List.cons_append, ← hbu2] at h1
        change StrictChain (a :: (u2 :: v2 ++ [x, y]))
        rw [List.cons_append, ← hbu2]
        exact StrictChain.cons hab h1

private theorem rev_chain_of_bar_aux {R : Nat} {B : Family}
    (hsub : ∀ S ∈ B, subsetMask S R = true) :
    ∀ {c : List Nat}, (∀ d ∈ c, d ∈ barFamily R B) → StrictChain c →
      StrictChain (c.map (sdiffMask R)).reverse ∧
      (∀ x t, c = x :: t → ∃ pre, (c.map (sdiffMask R)).reverse = pre ++ [sdiffMask R x]) := by
  intro c hc hch
  induction hch with
  | nil => exact ⟨StrictChain.nil, fun _ _ h => by cases h⟩
  | singleton a =>
    refine ⟨StrictChain.singleton _, fun x t h => ?_⟩
    cases h; exact ⟨[], by simp⟩
  | @cons a b t hab _ ih =>
    have hrec := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    obtain ⟨pre, hpre⟩ := hrec.2 b t rfl
    have ha_bar := hc a (by simp)
    have hb_bar := hc b (by simp)
    unfold barFamily at ha_bar hb_bar
    rw [List.mem_map] at ha_bar hb_bar
    rcases ha_bar with ⟨Sa, hSa, heqA⟩
    rcases hb_bar with ⟨Sb, hSb, heqB⟩
    have hst : strictSubsetMask Sb Sa = true := by
      rw [← heqB, ← heqA] at hab
      exact (sdiffMask_strictSubset_iff (hsub Sb hSb) (hsub Sa hSa)).mp hab
    have hSa_inv : sdiffMask R a = Sa := by rw [← heqA, sdiffMask_involutive (hsub Sa hSa)]
    have hSb_inv : sdiffMask R b = Sb := by rw [← heqB, sdiffMask_involutive (hsub Sb hSb)]
    have hpre' : ((b :: t).map (sdiffMask R)).reverse = pre ++ [Sb] := by
      simpa [hSb_inv] using hpre
    have hch2 := strictChain_snoc hrec.1 hpre' hst
    have hrev_eq : ((a :: b :: t).map (sdiffMask R)).reverse = pre ++ [Sb, Sa] := by
      have hsub1 : (List.map (sdiffMask R) t).reverse ++ [sdiffMask R b] = pre ++ [Sb] := by
        simpa [List.map_cons, List.reverse_cons] using hpre'
      simp only [List.map_cons, List.reverse_cons]
      rw [hsub1, hSa_inv, List.append_assoc]; rfl
    refine ⟨hrev_eq ▸ hch2, fun x t' h => ?_⟩
    cases h
    exact ⟨pre ++ [Sb], by simpa [List.append_assoc, hSa_inv] using hrev_eq⟩

theorem bar_height_le_of_height_le {R : Nat} {B : Family} {h : Nat}
    (hsub : ∀ S ∈ B, subsetMask S R = true) (hH : HeightAtMost B h) :
    HeightAtMost (barFamily R B) h := by
  intro c hc hch
  have hrev := (rev_chain_of_bar_aux hsub hc hch).1
  have hmem : ∀ a ∈ (c.map (sdiffMask R)).reverse, a ∈ B := by
    intro a ha
    rw [List.mem_reverse, List.mem_map] at ha
    rcases ha with ⟨d, hd, rfl⟩
    have hd_bar := hc d hd
    unfold barFamily at hd_bar; rw [List.mem_map] at hd_bar
    rcases hd_bar with ⟨S, hSB, rfl⟩
    rwa [sdiffMask_involutive (hsub S hSB)]
  have hlen := hH (c.map (sdiffMask R)).reverse hmem hrev
  simpa [List.length_reverse, List.length_map] using hlen

/-! ## Global Avoidance Double Counting -/

private theorem sum_map_comm {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    (L1.map (fun x => (L2.map (fun y => f x y)).sum)).sum =
    (L2.map (fun y => (L1.map (fun x => f x y)).sum)).sum := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction L2 with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons, List.sum_cons, ← ih]; simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction L2 with
    | nil => simp
    | cons y ys ih2 =>
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem sum_if_filter {α : Type} (L : List α) (p : α → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp <;> omega

theorem sum_sdiff_eq_not_freq (F : Family) (R : Nat) :
    (F.map (fun A => maskCard (sdiffMask R A))).sum =
    ((maskElems R).map (fun u => F.length - freq F u)).sum := by
  have hcard : ∀ A, maskCard (sdiffMask R A) =
      ((maskElems R).map (fun u => if !memBit u A then 1 else 0)).sum := fun A => by
    rw [sum_if_filter]
    unfold maskCard
    apply nodup_length_eq_of_iff (maskElems_nodup _) ((maskElems_nodup R).filter _)
    intro u
    rw [mem_maskElems, List.mem_filter, mem_maskElems, memBit_sdiffMask, Bool.and_eq_true]
  have h1 : (F.map (fun A => maskCard (sdiffMask R A))).sum =
      (F.map (fun A => ((maskElems R).map (fun u => if !memBit u A then 1 else 0)).sum)).sum := by
    congr 1; exact List.map_congr_left fun A _ => hcard A
  rw [h1, sum_map_comm]
  congr 1
  apply List.map_congr_left; intro u _
  rw [sum_if_filter]
  have hsp := length_filter_add_not F (fun A => memBit u A)
  unfold freq; omega

theorem sum_fibers_avoidSum {F : Family} {K R : Nat} (s : Nat)
    (hKR : (R &&& K) = 0)
    (hKlt : ∀ A ∈ F, (A &&& K) < (1 <<< s)) :
    ((List.range (1 <<< s)).map (fun p => avoidSum R (fiberTrace F K p))).sum =
    (F.map (fun A => maskCard (sdiffMask R A))).sum := by
  have hstep : ∀ A, sdiffMask R (sdiffMask A K) = sdiffMask R A := fun A => by
    apply mask_ext.mp; intro z
    have hk := congrArg (memBit z) hKR
    rw [memBit_and, memBit_zero] at hk
    simp only [memBit_sdiffMask]
    cases hzk : memBit z K <;> cases hza : memBit z A <;> cases hzr : memBit z R <;>
      simp [hzk, hzr] at hk ⊢
  have hfav : ∀ p, avoidSum R (fiberTrace F K p) =
      ((F.filter (fun A => (A &&& K) == p)).map (fun A => maskCard (sdiffMask R A))).sum := fun p => by
    unfold avoidSum fiberTrace
    rw [List.map_map]
    congr 1
    apply List.map_congr_left; intro A _
    exact congrArg maskCard (hstep A)
  have hmap : ((List.range (1 <<< s)).map (fun p => avoidSum R (fiberTrace F K p))).sum =
      ((List.range (1 <<< s)).map (fun p =>
        (F.map (fun A => if (A &&& K) == p then maskCard (sdiffMask R A) else 0)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro p _
    rw [hfav p]
    clear hfav hstep
    suffices ∀ L : List Nat,
        ((L.filter (fun A => (A &&& K) == p)).map (fun A => maskCard (sdiffMask R A))).sum =
        (L.map (fun A => if (A &&& K) == p then maskCard (sdiffMask R A) else 0)).sum from this F
    intro L
    induction L with
    | nil => simp
    | cons A t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : ((A &&& K) == p)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
  rw [hmap, sum_map_comm]
  congr 1
  apply List.map_congr_left; intro A hA
  have hlt := hKlt A hA
  have hsum : ∀ n, (A &&& K) < n →
      ((List.range n).map (fun p => if (A &&& K) == p then maskCard (sdiffMask R A) else 0)).sum =
      maskCard (sdiffMask R A) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases heq : (A &&& K) = m
      · have hzero : ((List.range m).map (fun p => if (A &&& K) == p then maskCard (sdiffMask R A) else 0)).sum = 0 := by
          clear ih hn
          suffices ∀ L : List Nat, (∀ p ∈ L, p < m) →
              (L.map (fun p => if (A &&& K) == p then maskCard (sdiffMask R A) else 0)).sum = 0 by
            exact this (List.range m) (fun p hp => List.mem_range.mp hp)
          intro L hL
          induction L with
          | nil => simp
          | cons q qs ihL =>
            have hqm := hL q (by simp)
            have hne : ((A &&& K) == q) = false := by simp [beq_eq_false_iff_ne]; omega
            simp only [List.map_cons, List.sum_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihL (fun r hr => hL r (by simp [hr]))
        rw [hzero]
        have heqb : ((A &&& K) == m) = true := beq_iff_eq.mpr heq
        rw [heqb]; simp
      · have hne : ((A &&& K) == m) = false := by simp [beq_eq_false_iff_ne, heq]
        have hm := ih (by omega)
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hm
  exact hsum (1 <<< s) hlt

theorem global_avoid_sum_lb {F : Family} {K R : Nat} (s t : Nat)
    (hlen : F.length = 2 * t) (hle : ∀ u, freq F u ≤ t)
    (hKR : (R &&& K) = 0)
    (hKlt : ∀ A ∈ F, (A &&& K) < (1 <<< s)) :
    maskCard R * t ≤ ((List.range (1 <<< s)).map (fun p => avoidSum R (fiberTrace F K p))).sum := by
  rw [sum_fibers_avoidSum s hKR hKlt, sum_sdiff_eq_not_freq]
  have hitem : ∀ L : List Nat, (∀ u ∈ L, t ≤ F.length - freq F u) →
      L.length * t ≤ (L.map (fun u => F.length - freq F u)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons u rest ih =>
      have hu := hL u (by simp)
      have hrec := ih (fun v hv => hL v (by simp [hv]))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      omega
  unfold maskCard
  exact hitem (maskElems R) (fun u _ => by have := hle u; omega)

/-! ## Height-2 Avoidance Upper Bounds (`lowFiberUb`) -/

private theorem two_union_eq_unionAll {B : Family} (hne : B ≠ []) (huc : UnionClosed B)
    (hH2 : HeightAtMost B 2) {S1 S2 : Nat} (h1 : S1 ∈ B) (h2 : S2 ∈ B)
    (h1M : S1 ≠ unionAll B) (h2M : S2 ≠ unionAll B) (hne12 : S1 ≠ S2) :
    (S1 ||| S2) = unionAll B := by
  let M := unionAll B
  have hM := unionAll_mem hne huc
  have hst1M : strictSubsetMask S1 M = true := strictSubsetMask_iff.mpr ⟨h1M, subset_unionAll h1⟩
  have hst2M : strictSubsetMask S2 M = true := strictSubsetMask_iff.mpr ⟨h2M, subset_unionAll h2⟩
  have hnot21 : ¬ subsetMask S2 S1 = true := fun hsub => by
    have hch : StrictChain [S2, S1, M] :=
      StrictChain.cons (strictSubsetMask_iff.mpr ⟨hne12.symm, hsub⟩)
        (StrictChain.cons hst1M (StrictChain.singleton M))
    have hc : ∀ x ∈ [S2, S1, M], x ∈ B := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; · exact h2
      rcases List.mem_cons.mp hx with rfl | hx; · exact h1
      simp at hx; subst hx; exact hM
    have := hH2 _ hc hch; simp at this
  have hst1u : strictSubsetMask S1 (S1 ||| S2) = true := by
    refine strictSubsetMask_iff.mpr ⟨fun heq => hnot21 ?_, subsetMask_or_left _ _⟩
    rw [heq]; exact subsetMask_or_right S1 S2
  exact Classical.byContradiction fun hneM => by
    have huB := huc S1 h1 S2 h2
    have hst_uM : strictSubsetMask (S1 ||| S2) M = true :=
      strictSubsetMask_iff.mpr ⟨hneM, subset_unionAll huB⟩
    have hch : StrictChain [S1, S1 ||| S2, M] :=
      StrictChain.cons hst1u (StrictChain.cons hst_uM (StrictChain.singleton M))
    have hc : ∀ x ∈ [S1, S1 ||| S2, M], x ∈ B := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; · exact h1
      rcases List.mem_cons.mp hx with rfl | hx; · exact huB
      simp at hx; subst hx; exact hM
    have := hH2 _ hc hch; simp at this

private theorem sum_filter_add_not (L : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

theorem lem_h2_avoidance_sum {R : Nat} {B : Family}
    (hnd : B.Nodup) (hne : B ≠ []) (huc : UnionClosed B) (hH2 : HeightAtMost B 2)
    (hsub : ∀ S ∈ B, subsetMask S R = true) :
    Int.ofNat (avoidSum R B) ≤
      Int.ofNat B.length * Int.ofNat (maskCard R) - Int.ofNat ((B.length - 1) * (B.length - 1)) := by
  let r := maskCard R
  let z := B.length
  let M := unionAll B
  have hM_mem : M ∈ B := unionAll_mem hne huc
  have hMR : subsetMask M R = true := hsub M hM_mem
  let m := maskCard M
  have hmr : m ≤ r := maskCard_le_of_subset hMR
  let rest := B.filter (· != M)
  have hrest_nd : rest.Nodup := hnd.filter _
  have hrest_len : rest.length + 1 = z := by
    have hsp := length_filter_add_not B (· == M)
    have h1 : B.filter (· == M) = [M] := nodup_filter_eq_singleton hnd hM_mem (· == M) (fun y => by simp)
    have hflt_len : (B.filter (fun x => !(x == M))).length = rest.length :=
      congrArg List.length (List.filter_congr fun _ _ => rfl)
    rw [h1, hflt_len] at hsp
    simp only [List.length_singleton] at hsp
    dsimp [z]; omega
  let diffs := rest.map (sdiffMask M)
  have hdiffs_inj : ∀ S1 ∈ rest, ∀ S2 ∈ rest, sdiffMask M S1 = sdiffMask M S2 → S1 = S2 := by
    intro S1 h1 S2 h2 heq
    have h1M := subset_unionAll (List.mem_filter.mp h1).1
    have h2M := subset_unionAll (List.mem_filter.mp h2).1
    have hres := congrArg (sdiffMask M) heq
    rwa [sdiffMask_involutive h1M, sdiffMask_involutive h2M] at hres
  have hdiffs_nd : diffs.Nodup := nodup_map_of_injOn hrest_nd hdiffs_inj
  have hdiffs_ne0 : ∀ d ∈ diffs, d ≠ 0 := by
    intro d hd
    rw [List.mem_map] at hd; rcases hd with ⟨S, hS, rfl⟩
    have hS' := List.mem_filter.mp hS
    have hneM : S ≠ M := by simpa using hS'.2
    intro h0
    have hMS : subsetMask M S = true := by
      rw [subsetMask_iff]; intro x hxM
      have hx := congrArg (memBit x) h0
      rw [memBit_sdiffMask, memBit_zero, hxM, Bool.true_and] at hx
      simpa using hx
    exact hneM (subsetMask_antisymm (subset_unionAll hS'.1) hMS)
  have hdiffs_sub : ∀ d ∈ diffs, subsetMask d M = true := by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨S, _, rfl⟩
    exact subsetMask_sdiff_left M S
  have hdiffs_disj : ∀ d1 ∈ diffs, ∀ d2 ∈ diffs, d1 ≠ d2 → (d1 &&& d2) = 0 := by
    intro d1 hd1 d2 hd2 hne12
    rw [List.mem_map] at hd1 hd2
    rcases hd1 with ⟨S1, hS1, rfl⟩
    rcases hd2 with ⟨S2, hS2, rfl⟩
    have h1' := List.mem_filter.mp hS1
    have h2' := List.mem_filter.mp hS2
    have hneS : S1 ≠ S2 := fun h => hne12 (by rw [h])
    have hu := two_union_eq_unionAll hne huc hH2 h1'.1 h2'.1 (by simpa using h1'.2) (by simpa using h2'.2) hneS
    rw [← sdiffMask_and_sdiffMask, hu]
    apply mask_ext.mp; intro x; rw [memBit_sdiffMask, memBit_zero]
    cases memBit x M <;> rfl
  have hm_lb : z - 1 ≤ m := by
    have hle := pairwise_disjoint_masks_le diffs M hdiffs_nd hdiffs_ne0 hdiffs_sub hdiffs_disj
    have hdl : diffs.length = rest.length := List.length_map _
    omega
  have hdiffs_sum : (diffs.map maskCard).sum ≤ m :=
    pairwise_disjoint_masks_sum_le diffs M hdiffs_nd hdiffs_sub hdiffs_disj
  have hsum_eq : avoidSum R B = z * (r - m) + (diffs.map maskCard).sum := by
    have hcard_S : ∀ S ∈ B, maskCard (sdiffMask R S) = (r - m) + maskCard (sdiffMask M S) := fun S hSB => by
      have hSM : subsetMask S M = true := subset_unionAll hSB
      have h1 := maskCard_sdiff (hsub S hSB)
      have h2 := maskCard_sdiff hMR
      have h3 := maskCard_sdiff hSM
      omega
    have hpart : ∀ L : List Nat, (∀ x ∈ L, x ∈ B) →
        (L.map (fun S => maskCard (sdiffMask R S))).sum =
        L.length * (r - m) + (L.map (fun S => maskCard (sdiffMask M S))).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        have ha := hcard_S a (hL a (by simp))
        have hrec := ih (fun x hx => hL x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have hsp : (B.map (fun S => maskCard (sdiffMask M S))).sum = (diffs.map maskCard).sum := by
      have hsf := sum_filter_add_not B (· == M) (fun S => maskCard (sdiffMask M S))
      have h1 : B.filter (· == M) = [M] := nodup_filter_eq_singleton hnd hM_mem (· == M) (fun y => by simp)
      have hz : sdiffMask M M = 0 := mask_ext.mp fun x => by
        rw [memBit_sdiffMask, memBit_zero]; cases memBit x M <;> rfl
      have hflt : B.filter (fun x => !(x == M)) = rest := List.filter_congr fun _ _ => rfl
      rw [h1, hflt, List.map_singleton, List.sum_singleton, hz, maskCard_zero, Nat.zero_add] at hsf
      rw [← hsf]
      simp [diffs, List.map_map, Function.comp_def]
    unfold avoidSum
    rw [hpart B (fun _ hx => hx), hsp]
  have hmul_ineq : (z - 1) * (z - 1) ≤ (z - 1) * m := Nat.mul_le_mul_left (z - 1) hm_lb
  have hz1 : z ≥ 1 := List.length_pos_of_mem hM_mem
  have hnat_bound : avoidSum R B + (z - 1) * (z - 1) ≤ z * r := by
    have halg : z * (r - m) + m + (z - 1) * m = z * r := by
      have hz_eq : z = (z - 1) + 1 := by omega
      have hr_eq : r = (r - m) + m := by omega
      grind
    omega
  have h_int : Int.ofNat (avoidSum R B + (z - 1) * (z - 1)) ≤ Int.ofNat (z * r) :=
    Int.ofNat_le.mpr hnat_bound
  rw [int_ofNat_add, int_ofNat_mul z r] at h_int
  simp only [Int.ofNat_eq_natCast] at h_int ⊢
  dsimp only [r, z] at h_int
  omega

theorem lem_h2_avoidance_free_low {R : Nat} {B : Family}
    (hnd : B.Nodup) (hne : B ≠ []) (hno0 : 0 ∉ B) (huc : UnionClosed B) (hH2 : HeightAtMost B 2)
    (hsub : ∀ S ∈ B, subsetMask S R = true) :
    Int.ofNat (avoidSum R B) ≤ lowFiberUb (maskCard R) B.length := by
  let r := maskCard R
  let z := B.length
  have hgeneral := lem_h2_avoidance_sum hnd hne huc hH2 hsub
  unfold lowFiberUb
  have hz0 : (B.length == 0) = false := by
    have : B.length ≥ 1 := List.length_pos_iff.mpr hne
    simp [beq_eq_false_iff_ne]; omega
  rw [hz0]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hz1 : B.length = 1
  · let M := unionAll B
    have hM : M ∈ B := unionAll_mem hne huc
    have hM0 : M ≠ 0 := fun h0 => hno0 (h0 ▸ hM)
    have hm1 : maskCard M ≥ 1 := maskCard_pos_iff.mpr hM0
    have hm_ub : maskCard M ≤ maskCard R := maskCard_le_of_subset (hsub _ hM)
    have hB1 : B = [M] := by
      cases B with
      | nil => exact False.elim (hne rfl)
      | cons a t =>
        cases t with
        | nil =>
          have : M = a := by unfold M unionAll; simp [Nat.zero_or]
          rw [this]
        | cons _ _ => simp at hz1
    have hav : avoidSum R B = maskCard R - maskCard M := by
      have hs := maskCard_sdiff (hsub M hM)
      have hm : avoidSum R [M] = maskCard (sdiffMask R M) := by
        unfold avoidSum; simp only [List.map_singleton, List.sum_singleton]
      rw [hB1, hm]; omega
    have hz1b : (B.length == 1) = true := beq_iff_eq.mpr hz1
    rw [hz1b]; simp only [↓reduceIte]
    have hr1 : maskCard R ≥ 1 := Nat.le_trans hm1 hm_ub
    simp only [hr1, ↓reduceIte]
    exact Int.ofNat_le.mpr (by omega)
  · have hz1b : (B.length == 1) = false := by simp [beq_eq_false_iff_ne, hz1]
    rw [hz1b]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz2 : B.length = 2
    · cases B with
      | nil => exact False.elim (hne rfl)
      | cons a t =>
        cases t with
        | nil => simp at hz2
        | cons b s =>
          cases s with
          | nil =>
            have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
            have ha0 : a ≠ 0 := fun h => hno0 (h ▸ by simp)
            have hb0 : b ≠ 0 := fun h => hno0 (h ▸ by simp)
            have haR := hsub a (by simp)
            have hbR := hsub b (by simp)
            have hca : maskCard a ≥ 1 := maskCard_pos_iff.mpr ha0
            have hcb : maskCard b ≥ 1 := maskCard_pos_iff.mpr hb0
            have hcr1 : maskCard a ≤ maskCard R := maskCard_le_of_subset haR
            have hcr2 : maskCard b ≤ maskCard R := maskCard_le_of_subset hbR
            have hs1 := maskCard_sdiff haR
            have hs2 := maskCard_sdiff hbR
            have hsum_av : avoidSum R [a, b] = (maskCard R - maskCard a) + (maskCard R - maskCard b) := by
              unfold avoidSum; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
            have hor_mem : (a ||| b) ∈ [a, b] := huc a (by simp) b (by simp)
            have hle3 : maskCard a + maskCard b ≥ 3 := by
              rcases List.mem_cons.mp hor_mem with heq | heq
              · have hst : strictSubsetMask b a = true := strictSubsetMask_iff.mpr ⟨hab.symm, by rw [← heq]; exact subsetMask_or_right _ _⟩
                have hlt := maskCard_lt_of_strictSubset hst; omega
              · simp at heq
                have hst : strictSubsetMask a b = true := strictSubsetMask_iff.mpr ⟨hab, by rw [← heq]; exact subsetMask_or_left _ _⟩
                have hlt := maskCard_lt_of_strictSubset hst; omega
            have hz2b : (([a, b] : Family).length == 2) = true := rfl
            rw [hz2b]; simp only [↓reduceIte]
            have hr2 : 2 * maskCard R ≥ 3 := by omega
            simp only [hr2, ↓reduceIte]
            change Int.ofNat (avoidSum R [a, b]) ≤ Int.ofNat (2 * maskCard R - 3)
            exact Int.ofNat_le.mpr (by omega)
          | cons _ _ => simp at hz2
    · have hz2b : (B.length == 2) = false := by simp [beq_eq_false_iff_ne, hz2]
      rw [hz2b]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hge0 : Int.ofNat (avoidSum R B) ≥ 0 := Int.natCast_nonneg _
      split
      · exact hgeneral
      · exfalso; exact absurd hgeneral (by omega)

/-! ## Height-3 Intersection-Closed Decomposition and N35a (`sigmaH3IcUb`) -/

def icAtoms (A : Family) : Family :=
  A.filter (fun X => (X != 0) && A.all (fun E => (E == 0) || (E == X) || !subsetMask E X))

def icRank2 (A : Family) : Family :=
  A.filter (fun B => (B != 0) && !(icAtoms A).any (· == B))

theorem lt_succ_kernelSqrt4 (n : Nat) : n < (kernelSqrt4 n + 1) * (kernelSqrt4 n + 1) := by
  unfold kernelSqrt4
  dsimp only
  split
  · split
    · assumption
    · have hmul : n ≤ n * n := Nat.le_mul_self n
      have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
      omega
  · split
    · assumption
    · have hmul : n ≤ n * n := Nat.le_mul_self n
      have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
      omega

theorem mem_icAtoms_iff {A : Family} {X : Nat} :
    X ∈ icAtoms A ↔ X ∈ A ∧ X ≠ 0 ∧ ∀ E ∈ A, E ≠ 0 → subsetMask E X = true → E = X := by
  unfold icAtoms
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hXA, hX0, hall⟩
    refine ⟨hXA, hX0, fun E hEA hE0 hsub => ?_⟩
    rcases hall E hEA with (h | h) | h
    · exact False.elim (hE0 h)
    · exact h
    · rw [hsub] at h; cases h
  · rintro ⟨hXA, hX0, hall⟩
    refine ⟨hXA, hX0, fun E hEA => ?_⟩
    by_cases hE0 : E = 0
    · exact Or.inl (Or.inl hE0)
    · by_cases hEX : E = X
      · exact Or.inl (Or.inr hEX)
      · by_cases hsub : subsetMask E X = true
        · exact False.elim (hEX (hall E hEA hE0 hsub))
        · exact Or.inr (Bool.eq_false_iff.mpr hsub)

theorem mem_icRank2_iff {A : Family} {B : Nat} :
    B ∈ icRank2 A ↔ B ∈ A ∧ B ≠ 0 ∧ B ∉ icAtoms A := by
  unfold icRank2
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  constructor
  · rintro ⟨hBA, hB0, hall⟩
    refine ⟨hBA, hB0, fun hmem => ?_⟩
    have htrue : (icAtoms A).any (· == B) = true := List.any_eq_true.mpr ⟨B, hmem, beq_iff_eq.mpr rfl⟩
    rw [hall] at htrue; cases htrue
  · rintro ⟨hBA, hB0, hnot⟩
    refine ⟨hBA, hB0, List.any_eq_false.mpr fun E hEA => ?_⟩
    simp only [beq_iff_eq]
    intro heq; exact hnot (heq ▸ hEA)

theorem ic_atom_exists_below {A : Family}
    {D : Nat} (hDA : D ∈ A) (hD0 : D ≠ 0) :
    ∃ X ∈ icAtoms A, subsetMask X D = true := by
  suffices ∀ k : Nat, ∀ E ∈ A, E ≠ 0 → maskCard E ≤ k → ∃ X ∈ icAtoms A, subsetMask X E = true from
    this (maskCard D) D hDA hD0 (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro E _ hE0 hk
    have := maskCard_pos_iff.mpr hE0
    omega
  | succ m ih =>
    intro E hEA hE0 hk
    by_cases hAt : E ∈ icAtoms A
    · exact ⟨E, hAt, subsetMask_refl E⟩
    · have hex : ∃ E' ∈ A, E' ≠ 0 ∧ subsetMask E' E = true ∧ E' ≠ E :=
        Classical.byContradiction fun hnone => hAt (mem_icAtoms_iff.mpr ⟨hEA, hE0, fun E' hE' hE'0 hsub =>
          Classical.byContradiction fun hne => hnone ⟨E', hE', hE'0, hsub, hne⟩⟩)
      rcases hex with ⟨E', hE'A, hE'0, hsub, hne⟩
      have hlt := maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hne, hsub⟩)
      obtain ⟨X, hX, hXE'⟩ := ih E' hE'A hE'0 (by omega)
      exact ⟨X, hX, subsetMask_trans hXE' hsub⟩

theorem ic_rank2_contains_atom {A : Family} {B : Nat} (hB : B ∈ icRank2 A) :
    ∃ X ∈ icAtoms A, strictSubsetMask X B = true := by
  have hB' := mem_icRank2_iff.mp hB
  obtain ⟨X, hX, hXB⟩ := ic_atom_exists_below hB'.1 hB'.2.1
  exact ⟨X, hX, strictSubsetMask_iff.mpr ⟨fun heq => hB'.2.2 (heq ▸ hX), hXB⟩⟩

private theorem sum_filter_add_not_dup_removed : True := trivial

theorem ic_partition_end_unused_placeholder : True := trivial

theorem ic_partition {A : Family} (hnd : A.Nodup) (h0 : 0 ∈ A) :
    A.length = 1 + (icAtoms A).length + (icRank2 A).length ∧
    barSum A = ((icAtoms A).map maskCard).sum + ((icRank2 A).map maskCard).sum := by
  let p0 : Nat → Bool := fun D => D != 0
  let pat : Nat → Bool := fun D => (icAtoms A).any (· == D)
  have h0eq : A.filter (fun D => !p0 D) = [0] :=
    nodup_filter_eq_singleton hnd h0 (fun D => !p0 D) (fun y => by simp [p0])
  have hf1 : (A.filter p0).filter pat = icAtoms A := by
    rw [List.filter_filter]
    unfold icAtoms
    apply List.filter_congr; intro D hD
    simp only [p0]
    cases hb : (D != 0)
    · simp
    · simp only [Bool.true_and]
      cases hc : pat D with
      | true =>
        have hc' := List.any_eq_true.mp hc
        rcases hc' with ⟨X, hX, hXD⟩
        unfold icAtoms at hX
        have hX' := List.mem_filter.mp hX
        rcases (Bool.and_eq_true _ _).mp hX'.2 with ⟨_, hall⟩
        have hEq : X = D := beq_iff_eq.mp hXD
        rw [← hEq]; simp [hall]
      | false =>
        change false = _
        symm
        rw [Bool.eq_false_iff]; intro hbad
        have hmem : D ∈ icAtoms A := List.mem_filter.mpr ⟨hD, Bool.and_eq_true _ _ |>.mpr ⟨hb, hbad⟩⟩
        have h1 : pat D = true := List.any_eq_true.mpr ⟨D, hmem, beq_iff_eq.mpr rfl⟩
        rw [h1] at hc; cases hc
  have hf2 : (A.filter p0).filter (fun D => !pat D) = icRank2 A := by
    rw [List.filter_filter]
    unfold icRank2
    apply List.filter_congr; intro B _
    exact Bool.and_comm _ _
  have hlen1 := length_filter_add_not A p0
  have hlen2 := length_filter_add_not (A.filter p0) pat
  rw [h0eq, List.length_singleton] at hlen1
  rw [hf1, hf2] at hlen2
  have hsum1 := sum_filter_add_not A p0 maskCard
  have hsum2 := sum_filter_add_not (A.filter p0) pat maskCard
  rw [h0eq, List.map_singleton, List.sum_singleton, maskCard_zero, Nat.add_zero] at hsum1
  rw [hf1, hf2] at hsum2
  unfold barSum
  omega

theorem ic_atoms_disjoint {A : Family} (hic : IntersectionClosed A)
    {X Y : Nat} (hX : X ∈ icAtoms A) (hY : Y ∈ icAtoms A) (hne : X ≠ Y) :
    (X &&& Y) = 0 := by
  have hX' := mem_icAtoms_iff.mp hX
  have hY' := mem_icAtoms_iff.mp hY
  exact Classical.byContradiction fun hne0 => by
    have hXY : (X &&& Y) ∈ A := hic X hX'.1 Y hY'.1
    have h1 := hX'.2.2 (X &&& Y) hXY hne0 (subsetMask_and_left X Y)
    have h2 := hY'.2.2 (X &&& Y) hXY hne0 (subsetMask_and_right X Y)
    exact hne (h1.symm.trans h2)

theorem ic_rank2_inter_in_zero_or_atoms {A : Family} (h0 : 0 ∈ A)
    (hic : IntersectionClosed A) (hH3 : HeightAtMost A 3)
    {B1 B2 : Nat} (h1 : B1 ∈ icRank2 A) (h2 : B2 ∈ icRank2 A) (hne : B1 ≠ B2) :
    (B1 &&& B2) = 0 ∨ (B1 &&& B2) ∈ icAtoms A := by
  have h1' := mem_icRank2_iff.mp h1
  have h2' := mem_icRank2_iff.mp h2
  by_cases hzero : (B1 &&& B2) = 0
  · exact Or.inl hzero
  · right
    have hinter : (B1 &&& B2) ∈ A := hic B1 h1'.1 B2 h2'.1
    by_cases hin : (B1 &&& B2) ∈ icAtoms A
    · exact hin
    · exfalso
      have hir2 : (B1 &&& B2) ∈ icRank2 A := mem_icRank2_iff.mpr ⟨hinter, hzero, hin⟩
      obtain ⟨X, hX, hXsub⟩ := ic_rank2_contains_atom hir2
      have hXA := (mem_icAtoms_iff.mp hX).1
      have hX0 := (mem_icAtoms_iff.mp hX).2.1
      by_cases heq : (B1 &&& B2) = B1
      · have hB12 : strictSubsetMask B1 B2 = true :=
          strictSubsetMask_iff.mpr ⟨hne, heq ▸ subsetMask_and_right B1 B2⟩
        have hch : StrictChain [0, X, B1, B2] :=
          StrictChain.cons (strictSubsetMask_zero hX0)
            (StrictChain.cons (heq ▸ hXsub) (StrictChain.cons hB12 (StrictChain.singleton B2)))
        have hc : ∀ m ∈ [0, X, B1, B2], m ∈ A := by
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm; · exact h0
          rcases List.mem_cons.mp hm with rfl | hm; · exact hXA
          rcases List.mem_cons.mp hm with rfl | hm; · exact h1'.1
          simp at hm; subst hm; exact h2'.1
        have := hH3 _ hc hch; simp at this
      · have hst : strictSubsetMask (B1 &&& B2) B1 = true :=
          strictSubsetMask_iff.mpr ⟨heq, subsetMask_and_left B1 B2⟩
        have hch : StrictChain [0, X, B1 &&& B2, B1] :=
          StrictChain.cons (strictSubsetMask_zero hX0)
            (StrictChain.cons hXsub (StrictChain.cons hst (StrictChain.singleton B1)))
        have hc : ∀ m ∈ [0, X, B1 &&& B2, B1], m ∈ A := by
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm; · exact h0
          rcases List.mem_cons.mp hm with rfl | hm; · exact hXA
          rcases List.mem_cons.mp hm with rfl | hm; · exact hinter
          simp at hm; subst hm; exact h1'.1
        have := hH3 _ hc hch; simp at this

theorem ic_rank2_not_strictSubset {A : Family} (h0 : 0 ∈ A) (hH3 : HeightAtMost A 3)
    {B1 B2 : Nat} (h1 : B1 ∈ icRank2 A) (h2 : B2 ∈ icRank2 A) :
    ¬ strictSubsetMask B1 B2 = true := fun hst => by
  have h1' := mem_icRank2_iff.mp h1
  have h2' := mem_icRank2_iff.mp h2
  obtain ⟨X, hX, hXsub⟩ := ic_rank2_contains_atom h1
  have hX' := mem_icAtoms_iff.mp hX
  have hch : StrictChain [0, X, B1, B2] :=
    StrictChain.cons (strictSubsetMask_zero hX'.2.1)
      (StrictChain.cons hXsub (StrictChain.cons hst (StrictChain.singleton B2)))
  have hc : ∀ m ∈ [0, X, B1, B2], m ∈ A := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm; · exact h0
    rcases List.mem_cons.mp hm with rfl | hm; · exact hX'.1
    rcases List.mem_cons.mp hm with rfl | hm; · exact h1'.1
    simp at hm; subst hm; exact h2'.1
  have := hH3 _ hc hch; simp at this

private theorem list_max_nat (L : List Nat) (hne : L ≠ []) (score : Nat → Nat) :
    ∃ x ∈ L, ∀ y ∈ L, score y ≤ score x := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b s =>
      obtain ⟨m, hm, hmax⟩ := ih (by simp)
      by_cases h : score m ≤ score a
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax y hyt) h
      · refine ⟨m, by simp [hm], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private theorem sum_degrees_eq_barSum {A : Family} {R : Nat}
    (hsub : ∀ D ∈ A, subsetMask D R = true) :
    barSum A = ((maskElems R).map (fun u => (A.filter (fun D => memBit u D)).length)).sum := by
  have hcard : ∀ D ∈ A, maskCard D = ((maskElems R).map (fun u => if memBit u D then 1 else 0)).sum := by
    intro D hD
    rw [sum_if_filter]
    unfold maskCard
    apply nodup_length_eq_of_iff (maskElems_nodup D) ((maskElems_nodup R).filter _)
    intro u
    rw [mem_maskElems, List.mem_filter, mem_maskElems]
    exact ⟨fun hu => ⟨subsetMask_iff.mp (hsub D hD) u hu, hu⟩, fun hu => hu.2⟩
  unfold barSum
  have h1 : (A.map maskCard).sum =
      (A.map (fun D => ((maskElems R).map (fun u => if memBit u D then 1 else 0)).sum)).sum := by
    congr 1; exact List.map_congr_left hcard
  rw [h1, sum_map_comm]
  congr 1; apply List.map_congr_left; intro u _
  exact sum_if_filter A (fun D => memBit u D)

theorem lem_p3_n35a_ic_core {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH3 : HeightAtMost A 3) :
    let r := maskCard R
    let a := (icAtoms A).length
    let b := (icRank2 A).length
    A.length = 1 + a + b ∧ a ≤ r ∧
    (a = 0 → b = 0 ∧ barSum A = 0) ∧
    (a = 1 → b ≤ r - 1 ∧ barSum A ≤ r + b * (r - b)) ∧
    (a ≥ 2 → b = 0 → barSum A ≤ r) ∧
    (a ≥ 2 → b ≥ 1 → ∃ d1 s1, 1 ≤ d1 ∧ d1 ≤ b ∧ d1 ≤ r - 1 ∧
      1 ≤ s1 ∧ s1 ≤ r - Nat.max d1 (a - 1) ∧
      barSum A ≤ r + d1 * s1 + Nat.min d1 (b + 1 - d1) * (r - s1)) := by
  intro r a b
  obtain ⟨hpart_len, hpart_sum⟩ := ic_partition hnd h0
  have hA1_nd : (icAtoms A).Nodup := hnd.filter _
  have hA2_nd : (icRank2 A).Nodup := hnd.filter _
  have hA1_ne0 : ∀ X ∈ icAtoms A, X ≠ 0 := fun X hX => (mem_icAtoms_iff.mp hX).2.1
  have hA1_sub : ∀ X ∈ icAtoms A, subsetMask X R = true := fun X hX => hsub X (mem_icAtoms_iff.mp hX).1
  have hA1_disj : ∀ X ∈ icAtoms A, ∀ Y ∈ icAtoms A, X ≠ Y → (X &&& Y) = 0 :=
    fun X hX Y hY hne => ic_atoms_disjoint hic hX hY hne
  have har : a ≤ r := pairwise_disjoint_masks_le (icAtoms A) R hA1_nd hA1_ne0 hA1_sub hA1_disj
  have hA1_sum : ((icAtoms A).map maskCard).sum ≤ r :=
    pairwise_disjoint_masks_sum_le (icAtoms A) R hA1_nd hA1_sub hA1_disj
  refine ⟨hpart_len, har, ?_, ?_, ?_, ?_⟩
  · intro ha0
    have hb0 : b = 0 := by
      cases h2 : icRank2 A with
      | nil => simp [b, h2]
      | cons B _ =>
        exfalso
        obtain ⟨X, hX, _⟩ := ic_rank2_contains_atom (h2 ▸ by simp : B ∈ icRank2 A)
        have hpos : (icAtoms A).length ≥ 1 := List.length_pos_of_mem hX
        omega
    have hA1_nil : icAtoms A = [] := List.eq_nil_of_length_eq_zero ha0
    have hA2_nil : icRank2 A = [] := List.eq_nil_of_length_eq_zero hb0
    rw [hpart_sum, hA1_nil, hA2_nil]; exact ⟨hb0, by simp⟩
  · intro ha1
    cases h1 : icAtoms A with
    | nil => simp [a, h1] at ha1
    | cons X0 t =>
      cases t with
      | cons _ _ => simp [a, h1] at ha1
      | nil =>
        have hX0 : X0 ∈ icAtoms A := by rw [h1]; simp
        have hX0' := mem_icAtoms_iff.mp hX0
        have hs0_pos : maskCard X0 ≥ 1 := maskCard_pos_iff.mpr hX0'.2.1
        have hX0R : subsetMask X0 R = true := hsub X0 hX0'.1
        have hA2_sub_X0 : ∀ B ∈ icRank2 A, strictSubsetMask X0 B = true := fun B hB => by
          obtain ⟨X, hX, hXB⟩ := ic_rank2_contains_atom hB
          rw [h1, List.mem_singleton] at hX
          subst hX; exact hXB
        let diffs := (icRank2 A).map (sdiffMask · X0)
        have hdiffs_inj : ∀ B1 ∈ icRank2 A, ∀ B2 ∈ icRank2 A,
            sdiffMask B1 X0 = sdiffMask B2 X0 → B1 = B2 := by
          intro B1 hB1 B2 hB2 heq
          have hst1 := (strictSubsetMask_iff.mp (hA2_sub_X0 B1 hB1)).2
          have hst2 := (strictSubsetMask_iff.mp (hA2_sub_X0 B2 hB2)).2
          rw [← or_sdiffMask_of_subset hst1, ← or_sdiffMask_of_subset hst2, heq]
        have hdiffs_nd : diffs.Nodup := nodup_map_of_injOn hA2_nd hdiffs_inj
        have hdiffs_ne0 : ∀ d ∈ diffs, d ≠ 0 := by
          intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨B, hB, rfl⟩
          have hst := strictSubsetMask_iff.mp (hA2_sub_X0 B hB)
          intro h0'
          have hsub_BX := subsetMask_iff.mpr fun z hzB => by
            have h0z := congrArg (memBit z) h0'
            rw [memBit_sdiffMask, memBit_zero, hzB, Bool.true_and] at h0z
            simpa using h0z
          exact hst.1 (subsetMask_antisymm hst.2 hsub_BX)
        have hdiffs_sub : ∀ d ∈ diffs, subsetMask d (sdiffMask R X0) = true := by
          intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨B, hB, rfl⟩
          have hBR := hsub B (mem_icRank2_iff.mp hB).1
          rw [subsetMask_iff]; intro z hz
          rw [memBit_sdiffMask, Bool.and_eq_true] at hz ⊢
          exact ⟨subsetMask_iff.mp hBR z hz.1, hz.2⟩
        have hdiffs_disj : ∀ d1 ∈ diffs, ∀ d2 ∈ diffs, d1 ≠ d2 → (d1 &&& d2) = 0 := by
          intro d1 hd1 d2 hd2 hne12
          rw [List.mem_map] at hd1 hd2
          rcases hd1 with ⟨B1, hB1, rfl⟩
          rcases hd2 with ⟨B2, hB2, rfl⟩
          have hneB : B1 ≠ B2 := fun h => hne12 (by rw [h])
          have hinter := ic_rank2_inter_in_zero_or_atoms h0 hic hH3 hB1 hB2 hneB
          have hX0_sub1 := (strictSubsetMask_iff.mp (hA2_sub_X0 B1 hB1)).2
          have hX0_sub2 := (strictSubsetMask_iff.mp (hA2_sub_X0 B2 hB2)).2
          have hX0_inter : subsetMask X0 (B1 &&& B2) = true :=
            subsetMask_iff.mpr fun z hz => by
              rw [memBit_and, subsetMask_iff.mp hX0_sub1 z hz, subsetMask_iff.mp hX0_sub2 z hz]; rfl
          have heqX0 : (B1 &&& B2) = X0 := by
            rcases hinter with h0' | hAt
            · exfalso
              have hsub0 := h0' ▸ hX0_inter
              have := maskCard_le_of_subset hsub0
              rw [maskCard_zero] at this; omega
            · rw [h1, List.mem_singleton] at hAt
              exact hAt
          apply mask_ext.mp; intro z
          have hbit := congrArg (memBit z) heqX0
          rw [memBit_and] at hbit
          simp only [memBit_and, memBit_sdiffMask, memBit_zero]
          cases hz1 : memBit z B1 <;> cases hz2 : memBit z B2 <;> cases hzx : memBit z X0 <;>
            simp [hz1, hz2, hzx] at hbit ⊢
        have hbr : b ≤ maskCard (sdiffMask R X0) := by
          have := pairwise_disjoint_masks_le diffs (sdiffMask R X0) hdiffs_nd hdiffs_ne0 hdiffs_sub hdiffs_disj
          simpa [diffs, List.length_map] using this
        have hcard_rx := maskCard_sdiff hX0R
        have hsum_diffs : (diffs.map maskCard).sum ≤ maskCard (sdiffMask R X0) :=
          pairwise_disjoint_masks_sum_le diffs (sdiffMask R X0) hdiffs_nd hdiffs_sub hdiffs_disj
        have hA2_sum : ((icRank2 A).map maskCard).sum = b * maskCard X0 + (diffs.map maskCard).sum := by
          have hsingle : ∀ B ∈ icRank2 A, maskCard B = maskCard X0 + maskCard (sdiffMask B X0) := by
            intro B hB
            have := maskCard_sdiff (strictSubsetMask_iff.mp (hA2_sub_X0 B hB)).2
            omega
          have hrec_fn : ∀ L : List Nat, (∀ x ∈ L, x ∈ icRank2 A) →
              (L.map maskCard).sum = L.length * maskCard X0 + (L.map (fun B => maskCard (sdiffMask B X0))).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons u v ihL =>
              have hu := hsingle u (hL u (by simp))
              have hv := ihL (fun y hy => hL y (by simp [hy]))
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
          have hr1 := hrec_fn (icRank2 A) (fun _ hx => hx)
          simpa [b, diffs, List.map_map, Function.comp_def] using hr1
        have hA1_s : ((icAtoms A).map maskCard).sum = maskCard X0 := by simp [h1]
        have hbm : b * maskCard X0 ≤ b * (r - b) := Nat.mul_le_mul_left b (by omega)
        refine ⟨by omega, ?_⟩
        rw [hpart_sum, hA1_s, hA2_sum]
        omega
  · intro _ hb0
    have hA2_nil : icRank2 A = [] := List.eq_nil_of_length_eq_zero hb0
    rw [hpart_sum, hA2_nil]; simp only [List.map_nil, List.sum_nil, Nat.add_zero]; exact hA1_sum
  · intro ha2 hb1
    have hA1_ne : icAtoms A ≠ [] := fun h => by simp [a, h] at ha2
    let degA2 : Nat → Nat := fun X => ((icRank2 A).filter (fun B => subsetMask X B)).length
    obtain ⟨X1, hX1, hX1_max⟩ := list_max_nat (icAtoms A) hA1_ne degA2
    let d1 := degA2 X1
    let s1 := maskCard X1
    have hd1_le_b : d1 ≤ b := List.length_filter_le _ _
    have hX1' := mem_icAtoms_iff.mp hX1
    have hs1_pos : 1 ≤ s1 := maskCard_pos_iff.mpr hX1'.2.1
    have hA2_ne : icRank2 A ≠ [] := fun h => by simp [b, h] at hb1
    have hd1_pos : 1 ≤ d1 := by
      cases h2 : icRank2 A with
      | nil => exact False.elim (hA2_ne h2)
      | cons B0 _ =>
        have hB0 : B0 ∈ icRank2 A := by rw [h2]; simp
        obtain ⟨X0, hX0, hX0B⟩ := ic_rank2_contains_atom hB0
        have hdeg0 : 1 ≤ degA2 X0 :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hB0, (strictSubsetMask_iff.mp hX0B).2⟩)
        exact Nat.le_trans hdeg0 (hX1_max X0 hX0)
    let A2_1 := (icRank2 A).filter (fun B => subsetMask X1 B)
    let diffs1 := A2_1.map (sdiffMask · X1)
    have hA2_1_nd : A2_1.Nodup := hA2_nd.filter _
    have hdiffs1_inj : ∀ B1 ∈ A2_1, ∀ B2 ∈ A2_1, sdiffMask B1 X1 = sdiffMask B2 X1 → B1 = B2 := by
      intro B1 h1 B2 h2 heq
      have h1' := (List.mem_filter.mp h1).2
      have h2' := (List.mem_filter.mp h2).2
      rw [← or_sdiffMask_of_subset h1', ← or_sdiffMask_of_subset h2', heq]
    have hdiffs1_nd : diffs1.Nodup := nodup_map_of_injOn hA2_1_nd hdiffs1_inj
    have hdiffs1_ne0 : ∀ d ∈ diffs1, d ≠ 0 := by
      intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨B, hB, rfl⟩
      have hB' := List.mem_filter.mp hB
      have hneX : B ≠ X1 := fun heq => (mem_icRank2_iff.mp hB'.1).2.2 (heq ▸ hX1)
      intro h0'
      have hsub_BX : subsetMask B X1 = true := subsetMask_iff.mpr fun z hz => by
        have := congrArg (memBit z) h0'
        rw [memBit_sdiffMask, memBit_zero, hz, Bool.true_and] at this; simpa using this
      exact hneX (subsetMask_antisymm hsub_BX hB'.2)
    have hdiffs1_sub : ∀ d ∈ diffs1, subsetMask d (sdiffMask R X1) = true := by
      intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨B, hB, rfl⟩
      have hBR := hsub B (mem_icRank2_iff.mp (List.mem_filter.mp hB).1).1
      rw [subsetMask_iff]; intro z hz
      rw [memBit_sdiffMask, Bool.and_eq_true] at hz ⊢
      exact ⟨subsetMask_iff.mp hBR z hz.1, hz.2⟩
    have hdiffs1_disj : ∀ d1_ ∈ diffs1, ∀ d2_ ∈ diffs1, d1_ ≠ d2_ → (d1_ &&& d2_) = 0 := by
      intro da hda db hdb hneab
      rw [List.mem_map] at hda hdb
      rcases hda with ⟨B1, hB1, rfl⟩
      rcases hdb with ⟨B2, hB2, rfl⟩
      have hB1' := List.mem_filter.mp hB1
      have hB2' := List.mem_filter.mp hB2
      have hneB : B1 ≠ B2 := fun h => hneab (by rw [h])
      have hinter := ic_rank2_inter_in_zero_or_atoms h0 hic hH3 hB1'.1 hB2'.1 hneB
      have hX1_inter : subsetMask X1 (B1 &&& B2) = true := subsetMask_iff.mpr fun z hz => by
        rw [memBit_and, subsetMask_iff.mp hB1'.2 z hz, subsetMask_iff.mp hB2'.2 z hz]; rfl
      have heqX1 : (B1 &&& B2) = X1 := by
        rcases hinter with h0' | hAt
        · exfalso
          have := maskCard_le_of_subset (h0' ▸ hX1_inter)
          rw [maskCard_zero] at this; omega
        · exact Classical.byContradiction fun heq => by
            have h0'' := ic_atoms_disjoint hic hX1 hAt (fun h => heq h.symm)
            have hsub0 : subsetMask X1 0 = true := subsetMask_iff.mpr fun z hz => by
              have hz_i := subsetMask_iff.mp hX1_inter z hz
              have hbit := congrArg (memBit z) h0''
              rw [memBit_and, hz, hz_i, Bool.true_and, memBit_zero] at hbit
              cases hbit
            have := maskCard_le_of_subset hsub0; rw [maskCard_zero] at this; omega
      apply mask_ext.mp; intro z
      have hbit := congrArg (memBit z) heqX1
      rw [memBit_and] at hbit
      simp only [memBit_and, memBit_sdiffMask, memBit_zero]
      cases hb1 : memBit z B1 <;> cases hb2 : memBit z B2 <;> cases hzx : memBit z X1 <;>
        simp [hb1, hb2, hzx] at hbit ⊢
    have hd1_le_rs1 : d1 ≤ maskCard (sdiffMask R X1) := by
      have := pairwise_disjoint_masks_le diffs1 (sdiffMask R X1) hdiffs1_nd hdiffs1_ne0 hdiffs1_sub hdiffs1_disj
      simpa [d1, degA2, A2_1, diffs1, List.length_map] using this
    have hcard_RX1 := maskCard_sdiff (hA1_sub X1 hX1)
    have hd1_le_r1 : d1 ≤ r - 1 := by omega
    have hs1_le_ra : s1 + (a - 1) ≤ r := by
      let restA1 := (icAtoms A).filter (· != X1)
      have hrest_nd : restA1.Nodup := hA1_nd.filter _
      have hrest_ne0 : ∀ Y ∈ restA1, Y ≠ 0 := fun Y hY => hA1_ne0 Y (List.mem_filter.mp hY).1
      have hrest_sub : ∀ Y ∈ restA1, subsetMask Y (sdiffMask R X1) = true := by
        intro Y hY
        have hY' := List.mem_filter.mp hY
        have hneY : Y ≠ X1 := by simpa using hY'.2
        have hdis := hA1_disj Y hY'.1 X1 hX1 hneY
        rw [subsetMask_iff]; intro z hzY
        rw [memBit_sdiffMask, Bool.and_eq_true]
        refine ⟨subsetMask_iff.mp (hA1_sub Y hY'.1) z hzY, ?_⟩
        cases hz1 : memBit z X1 with
        | false => rfl
        | true =>
          have hbit := congrArg (memBit z) hdis
          rw [memBit_and, hzY, hz1, memBit_zero] at hbit; cases hbit
      have hrest_disj : ∀ Y1 ∈ restA1, ∀ Y2 ∈ restA1, Y1 ≠ Y2 → (Y1 &&& Y2) = 0 :=
        fun Y1 h1 Y2 h2 => hA1_disj Y1 (List.mem_filter.mp h1).1 Y2 (List.mem_filter.mp h2).1
      have hle_rest := pairwise_disjoint_masks_le restA1 (sdiffMask R X1) hrest_nd hrest_ne0 hrest_sub hrest_disj
      have hsp := length_filter_add_not (icAtoms A) (· == X1)
      have hlen_x1 : ((icAtoms A).filter (· == X1)).length = 1 := by
        rw [nodup_filter_eq_singleton hA1_nd hX1 (· == X1) (fun z => by simp)]
        simp
      have hflt_eq : restA1 = (icAtoms A).filter (fun z => !(z == X1)) := List.filter_congr fun _ _ => rfl
      rw [hlen_x1] at hsp
      rw [hflt_eq] at hle_rest
      omega
    have hdeg_in_X1 : ∀ u, memBit u X1 = true →
        (A.filter (fun D => memBit u D)).length ≤ 1 + d1 := by
      intro u huX1
      let L := A.filter (fun D => memBit u D)
      have hL_sub : ∀ D ∈ L, D = X1 ∨ D ∈ A2_1 := by
        intro D hD
        have hD' := List.mem_filter.mp hD
        have hD0 : D ≠ 0 := fun h => by rw [h, memBit_zero] at hD'; cases hD'.2
        by_cases hAt : D ∈ icAtoms A
        · by_cases hDX : D = X1
          · exact Or.inl hDX
          · exfalso
            have hbit := congrArg (memBit u) (hA1_disj D hAt X1 hX1 hDX)
            rw [memBit_and, hD'.2, huX1, memBit_zero] at hbit; cases hbit
        · right
          have hBr2 : D ∈ icRank2 A := mem_icRank2_iff.mpr ⟨hD'.1, hD0, hAt⟩
          refine List.mem_filter.mpr ⟨hBr2, ?_⟩
          have hinter : (X1 &&& D) ∈ A := hic X1 hX1'.1 D hD'.1
          have hne0 : (X1 &&& D) ≠ 0 := fun h0' => by
            have hb := congrArg (memBit u) h0'
            rw [memBit_and, huX1, hD'.2, memBit_zero] at hb; cases hb
          have heq := hX1'.2.2 (X1 &&& D) hinter hne0 (subsetMask_and_left X1 D)
          rw [← heq]; exact subsetMask_and_right X1 D
      have hL_nd : L.Nodup := hnd.filter _
      have hsub_app : ∀ D ∈ L, D ∈ X1 :: A2_1 := fun D hD => by
        rcases hL_sub D hD with rfl | hmem
        · simp
        · exact List.mem_cons_of_mem _ hmem
      have hle := nodup_length_le_of_subset hL_nd hsub_app
      rw [List.length_cons] at hle
      exact Nat.le_trans hle (by dsimp [d1, degA2, A2_1]; omega)
    have hdeg_out_X1 : ∀ u, memBit u X1 = false →
        (A.filter (fun D => memBit u D)).length ≤ 1 + Nat.min d1 (b + 1 - d1) := by
      intro u huX1
      let L := A.filter (fun D => memBit u D)
      by_cases hL_empty : L = []
      · simp [L, hL_empty]
      · have hicL : ∀ x ∈ L, ∀ y ∈ L, (x &&& y) ∈ L := by
          intro x hx y hy
          have hx' := List.mem_filter.mp hx
          have hy' := List.mem_filter.mp hy
          exact List.mem_filter.mpr ⟨hic x hx'.1 y hy'.1, by rw [memBit_and, hx'.2, hy'.2]; rfl⟩
        let M_u := interAll (L.head hL_empty) L
        have hMu_L : M_u ∈ L := interAll_mem hL_empty hicL
        have hMu_A : M_u ∈ A := (List.mem_filter.mp hMu_L).1
        have huMu : memBit u M_u = true := (List.mem_filter.mp hMu_L).2
        have hMu0 : M_u ≠ 0 := fun h => by rw [h, memBit_zero] at huMu; cases huMu
        have hMu_sub_L : ∀ D ∈ L, subsetMask M_u D = true := fun D hD => interAll_subset hD
        by_cases hMu_r2 : M_u ∈ icRank2 A
        · have honly : ∀ D ∈ L, D = M_u := fun D hD =>
            Classical.byContradiction fun hne => by
              have hst := strictSubsetMask_iff.mpr ⟨fun heq => hne heq.symm, hMu_sub_L D hD⟩
              have hD_r2 : D ∈ icRank2 A := by
                have hD' := List.mem_filter.mp hD
                have hD0 : D ≠ 0 := fun h => by rw [h, memBit_zero] at hD'; cases hD'.2
                refine mem_icRank2_iff.mpr ⟨hD'.1, hD0, fun hAt => ?_⟩
                have hMeq := (mem_icAtoms_iff.mp hAt).2.2 M_u hMu_A hMu0 (hMu_sub_L D hD)
                exact hne hMeq.symm
              exact ic_rank2_not_strictSubset h0 hH3 hMu_r2 hD_r2 hst
          have hle := nodup_length_le_of_subset (hnd.filter _) (fun D hD => List.mem_singleton.mpr (honly D hD))
          simp only [List.length_singleton] at hle
          change (A.filter (fun D => memBit u D)).length ≤ 1 + Nat.min d1 (b + 1 - d1)
          simp only [Nat.min_def]; split <;> omega
        · have hMu_atom : M_u ∈ icAtoms A := mem_icAtoms_iff.mpr ⟨hMu_A, hMu0, fun E hE hE0 hsubE =>
            Classical.byContradiction fun hne => hMu_r2 (mem_icRank2_iff.mpr ⟨hMu_A, hMu0,
              fun hAt => hne ((mem_icAtoms_iff.mp hAt).2.2 E hE hE0 hsubE)⟩)⟩
          have hMu_ne_X1 : M_u ≠ X1 := fun heq => by rw [heq, huX1] at huMu; cases huMu
          let Y_A2 := (icRank2 A).filter (fun B => subsetMask M_u B)
          have hL_sub_Y : ∀ D ∈ L, D ∈ M_u :: Y_A2 := by
            intro D hD
            by_cases hDMu : D = M_u
            · simp [hDMu]
            · apply List.mem_cons_of_mem
              have hD' := List.mem_filter.mp hD
              have hD0 : D ≠ 0 := fun h => by rw [h, memBit_zero] at hD'; cases hD'.2
              have hD_notAt : D ∉ icAtoms A := fun hAt =>
                hDMu ((mem_icAtoms_iff.mp hAt).2.2 M_u hMu_A hMu0 (hMu_sub_L D hD)).symm
              exact List.mem_filter.mpr ⟨mem_icRank2_iff.mpr ⟨hD'.1, hD0, hD_notAt⟩, hMu_sub_L D hD⟩
          have hL_le_Y : (A.filter (fun D => memBit u D)).length ≤ 1 + Y_A2.length := by
            have hle := nodup_length_le_of_subset (hnd.filter _) hL_sub_Y
            rw [List.length_cons] at hle
            omega
          have hY_le_d1 : Y_A2.length ≤ d1 := hX1_max M_u hMu_atom
          have hY_le_b1 : Y_A2.length ≤ b + 1 - d1 := by
            have hsp_Y := length_filter_add_not Y_A2 (fun B => subsetMask X1 B)
            have h1_eq : Y_A2.filter (fun B => subsetMask X1 B) = A2_1.filter (fun B => subsetMask M_u B) := by
              unfold Y_A2 A2_1
              rw [List.filter_filter, List.filter_filter]
              apply List.filter_congr; intro B _
              exact Bool.and_comm _ _
            have h2_le : (Y_A2.filter (fun B => !subsetMask X1 B)).length ≤ b - d1 := by
              have hsp_b := length_filter_add_not (icRank2 A) (fun B => subsetMask X1 B)
              have hsub2 : ∀ B ∈ Y_A2.filter (fun B => !subsetMask X1 B),
                  B ∈ (icRank2 A).filter (fun B => !subsetMask X1 B) := by
                intro B hB
                have hB' := List.mem_filter.mp hB
                have hBY := List.mem_filter.mp hB'.1
                exact List.mem_filter.mpr ⟨hBY.1, hB'.2⟩
              have hle2 := nodup_length_le_of_subset ((hA2_nd.filter _).filter _) hsub2
              change (Y_A2.filter (fun B => !subsetMask X1 B)).length ≤ _ at hle2
              dsimp only [b, d1, degA2, A2_1] at *
              omega
            have h1_le1 : (A2_1.filter (fun B => subsetMask M_u B)).length ≤ 1 := by
              cases hf : A2_1.filter (fun B => subsetMask M_u B) with
              | nil => simp
              | cons B1 t =>
                cases t with
                | nil => simp
                | cons B2 _ =>
                  exfalso
                  have hndf : (B1 :: B2 :: _).Nodup := hf ▸ (hA2_1_nd.filter _)
                  have hneB : B1 ≠ B2 := fun heq => (List.nodup_cons.mp hndf).1 (by simp [heq])
                  have hB1f := List.mem_filter.mp (hf ▸ (by simp : B1 ∈ B1 :: B2 :: _))
                  have hB2f := List.mem_filter.mp (hf ▸ (by simp : B2 ∈ B1 :: B2 :: _))
                  have hB1_a21 := List.mem_filter.mp hB1f.1
                  have hB2_a21 := List.mem_filter.mp hB2f.1
                  have hinter := ic_rank2_inter_in_zero_or_atoms h0 hic hH3 hB1_a21.1 hB2_a21.1 hneB
                  have hsub_Mu : subsetMask M_u (B1 &&& B2) = true := subsetMask_iff.mpr fun z hz => by
                    rw [memBit_and, subsetMask_iff.mp hB1f.2 z hz, subsetMask_iff.mp hB2f.2 z hz]; rfl
                  have hsub_X1 : subsetMask X1 (B1 &&& B2) = true := subsetMask_iff.mpr fun z hz => by
                    rw [memBit_and, subsetMask_iff.mp hB1_a21.2 z hz, subsetMask_iff.mp hB2_a21.2 z hz]; rfl
                  rcases hinter with h0' | hAt
                  · have hbit := congrArg (memBit u) h0'
                    rw [subsetMask_iff.mp hsub_Mu u huMu, memBit_zero] at hbit; cases hbit
                  · have hAt' := mem_icAtoms_iff.mp hAt
                    have e1 := hAt'.2.2 M_u hMu_A hMu0 hsub_Mu
                    have e2 := hAt'.2.2 X1 hX1'.1 hX1'.2.1 hsub_X1
                    exact hMu_ne_X1 (e1.trans e2.symm)
            rw [h1_eq] at hsp_Y
            omega
          change (A.filter (fun D => memBit u D)).length ≤ 1 + Nat.min d1 (b + 1 - d1)
          simp only [Nat.min_def]; split <;> omega
    have hsum_deg := sum_degrees_eq_barSum hsub
    let degFun : Nat → Nat := fun u => (A.filter (fun D => memBit u D)).length
    have hsplit_R := sum_filter_add_not (maskElems R) (fun u => memBit u X1) degFun
    have hlen_in : ((maskElems R).filter (fun u => memBit u X1)).length = s1 := by
      apply nodup_length_eq_of_iff ((maskElems_nodup R).filter _) (maskElems_nodup X1)
      intro u; rw [List.mem_filter, mem_maskElems, mem_maskElems]
      exact ⟨fun h => h.2, fun hu => ⟨subsetMask_iff.mp (hA1_sub X1 hX1) u hu, hu⟩⟩
    have hlen_out : ((maskElems R).filter (fun u => !memBit u X1)).length = r - s1 := by
      have hsp := length_filter_add_not (maskElems R) (fun u => memBit u X1)
      rw [hlen_in] at hsp; unfold r maskCard; omega
    have hconst_le : ∀ (L : List Nat) (c : Nat), (∀ u ∈ L, degFun u ≤ c) →
        (L.map degFun).sum ≤ L.length * c := by
      intro L c hc
      induction L with
      | nil => simp
      | cons x xs ih =>
        have hx := hc x (by simp)
        have hxs := ih (fun y hy => hc y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have hin_ub := hconst_le ((maskElems R).filter (fun u => memBit u X1)) (1 + d1)
      (fun u hu => hdeg_in_X1 u (List.mem_filter.mp hu).2)
    have hout_ub := hconst_le ((maskElems R).filter (fun u => !memBit u X1)) (1 + Nat.min d1 (b + 1 - d1))
      (fun u hu => hdeg_out_X1 u (by simpa using (List.mem_filter.mp hu).2))
    rw [hlen_in] at hin_ub
    rw [hlen_out] at hout_ub
    refine ⟨d1, s1, hd1_pos, hd1_le_b, hd1_le_r1, hs1_pos, by dsimp [s1, r]; simp only [Nat.max_def]; split <;> omega, ?_⟩
    rw [hsum_deg, ← hsplit_R]
    have halg : s1 * (1 + d1) + (r - s1) * (1 + Nat.min d1 (b + 1 - d1)) =
        r + d1 * s1 + Nat.min d1 (b + 1 - d1) * (r - s1) := by
      have : s1 ≤ r := by dsimp [s1, r]; omega
      grind
    dsimp only [degFun, r, s1, b] at hin_ub hout_ub hsplit_R halg ⊢
    omega

theorem lem_p3_n35a_bound {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH3 : HeightAtMost A 3) :
    16 * Int.ofNat (barSum A) - 8 * Int.ofNat (maskCard R) * Int.ofNat A.length ≤
      Int.ofNat (maskCard R) * Int.ofNat (maskCard R) := by
  have hcore := lem_p3_n35a_ic_core hnd h0 hic hsub hH3
  dsimp only at hcore
  rcases hcore with ⟨hpart_len, har, ha0, ha1, ha20, ha21⟩
  have hr2 : (0 : Int) ≤ Int.ofNat (maskCard R) * Int.ofNat (maskCard R) := int_sq_nonneg _
  simp only [Int.ofNat_eq_natCast] at hr2 ⊢
  by_cases hcase0 : (icAtoms A).length = 0
  · obtain ⟨hb0, hsum0⟩ := ha0 hcase0
    have hlen1 : A.length = 1 := by omega
    rw [hsum0, hlen1]; simp; omega
  · by_cases hcase1 : (icAtoms A).length = 1
    · obtain ⟨hb_ub, hsum1⟩ := ha1 hcase1
      have hlen : A.length = (icRank2 A).length + 2 := by omega
      have hbd := n35a_a1_bound (Int.ofNat (maskCard R)) (Int.ofNat (icRank2 A).length)
      simp only [Int.ofNat_eq_natCast] at hbd
      rw [hlen]
      have hb_le : (icRank2 A).length ≤ maskCard R := by omega
      have h1 := Int.ofNat_le.mpr hsum1
      rw [natCast_add_int, natCast_mul_int, natCast_sub_int hb_le] at h1
      have h2_eq : (↑(2 : Nat) : Int) = 2 := rfl
      rw [natCast_add_int, h2_eq]
      omega
    · have ha_ge2 : (icAtoms A).length ≥ 2 := by omega
      by_cases hb0 : (icRank2 A).length = 0
      · have hsum := ha20 ha_ge2 hb0
        have hA3 : (↑(3 : Nat) : Int) ≤ ↑A.length := Int.ofNat_le.mpr (by omega)
        have h3_eq : (↑(3 : Nat) : Int) = 3 := rfl
        rw [h3_eq] at hA3
        have hmul3 : 8 * (↑(maskCard R) : Int) * ↑A.length ≥ 8 * ↑(maskCard R) * 3 :=
          Int.mul_le_mul_of_nonneg_left hA3 (by omega)
        omega
      · have hb_ge1 : (icRank2 A).length ≥ 1 := by omega
        obtain ⟨d1, s1, hd1_pos, hd1_ub, hd1_r1, hs1_pos, hs1_ub, hsum⟩ := ha21 ha_ge2 hb_ge1
        have hs1_le : s1 ≤ maskCard R := by omega
        have hs1_ub_d1 : s1 + d1 ≤ maskCard R := by
          simp only [Nat.max_def] at hs1_ub; split at hs1_ub <;> omega
        have hsum_int : (↑(barSum A) : Int) ≤ ↑(maskCard R) + ↑d1 * ↑s1 +
            ↑(Nat.min d1 ((icRank2 A).length + 1 - d1)) * (↑(maskCard R) - ↑s1) := by
          have h1 := Int.ofNat_le.mpr hsum
          rw [natCast_add_int, natCast_add_int, natCast_mul_int, natCast_mul_int, natCast_sub_int hs1_le] at h1
          exact h1
        have hmin : (if (↑d1 : Int) ≤ ↑(icRank2 A).length + 1 - ↑d1 then (↑d1 : Int)
            else ↑(icRank2 A).length + 1 - ↑d1) =
            ↑(Nat.min d1 ((icRank2 A).length + 1 - d1)) := by
          simp only [Nat.min_def]; split <;> split <;> omega
        have hbd := n35a_general_bound (↑(maskCard R) : Int) (↑(icAtoms A).length : Int)
          (↑(icRank2 A).length : Int) (↑d1 : Int) (↑s1 : Int) (↑(barSum A) : Int)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hmin]; exact hsum_int)
        have hlen : (↑A.length : Int) = ↑(icAtoms A).length + ↑(icRank2 A).length + 1 := by
          rw [hpart_len, natCast_add_int, natCast_add_int]; omega
        rw [hlen]; exact hbd

theorem lem_p3_n35a_ic_ub {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH3 : HeightAtMost A 3) :
    Int.ofNat (barSum A) ≤ sigmaH3IcUb (maskCard R) A.length := by
  have hcore := lem_p3_n35a_ic_core hnd h0 hic hsub hH3
  dsimp only at hcore
  rcases hcore with ⟨hpart_len, har, ha0, ha1, ha20, ha21⟩
  unfold sigmaH3IcUb
  by_cases hz1 : A.length ≤ 1
  · have hz_eq1 : A.length = 1 := by
      have : A.length ≥ 1 := List.length_pos_of_mem h0
      omega
    have ha0' : (icAtoms A).length = 0 := by omega
    obtain ⟨_, hsum0⟩ := ha0 ha0'
    have hor : (A.length ≤ 1 || maskCard R == 0) = true := by simp [hz1]
    rw [hor]; simp; omega
  · have hr_pos : maskCard R ≥ 1 := by
      have ha1_pos : (icAtoms A).length ≥ 1 :=
        Classical.byContradiction fun h0a => by
          have ha0' : (icAtoms A).length = 0 := by omega
          obtain ⟨hb0', _⟩ := ha0 ha0'
          omega
      omega
    have h0b : (A.length ≤ 1 || maskCard R == 0) = false := by simp; omega
    rw [h0b]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz2 : A.length = 2
    · have ha1' : (icAtoms A).length = 1 := by omega
      obtain ⟨_, hsum1⟩ := ha1 ha1'
      have hb0' : (icRank2 A).length = 0 := by omega
      rw [hb0', Nat.zero_mul, Nat.add_zero] at hsum1
      have hz2b : (A.length == 2) = true := beq_iff_eq.mpr hz2
      rw [hz2b]; simp only [↓reduceIte]
      exact Int.ofNat_le.mpr hsum1
    · have hz3 : A.length ≥ 3 := by omega
      have h2b : (A.length == 2) = false := by simp [beq_eq_false_iff_ne, hz2]
      rw [h2b]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hca : (icAtoms A).length = 1
      · obtain ⟨hb_ub, hsum1⟩ := ha1 hca
        have hb_eq : (icRank2 A).length = A.length - 2 := by omega
        rw [hb_eq] at hb_ub hsum1
        have hle_acc := (le_natFoldMax (fun a0 => sigmaH3IcUbAux (maskCard R) (A.length - 1 - (a0 + 1)) (a0 + 1))
          (Nat.min (maskCard R) (A.length - 1))
          (if A.length - 2 ≤ maskCard R - 1 then Int.ofNat (maskCard R + (A.length - 2) * (maskCard R - (A.length - 2))) else 0)).1
        have hsum1' : Int.ofNat (barSum A) ≤
            Int.ofNat (maskCard R + (A.length - 2) * (maskCard R - (A.length - 2))) :=
          Int.ofNat_le.mpr hsum1
        simp only [hb_ub, ↓reduceIte] at hle_acc ⊢
        exact Int.le_trans hsum1' hle_acc
      · have ha_ge2 : (icAtoms A).length ≥ 2 :=
          Classical.byContradiction fun hlt => by
            have ha0' : (icAtoms A).length = 0 := by omega
            obtain ⟨hb0', _⟩ := ha0 ha0'
            omega
        have ha_idx_lt : (icAtoms A).length - 1 < Nat.min (maskCard R) (A.length - 1) := by
          simp only [Nat.min_def]; split <;> omega
        have hle_aux := (le_natFoldMax (fun a0 => sigmaH3IcUbAux (maskCard R) (A.length - 1 - (a0 + 1)) (a0 + 1))
          (Nat.min (maskCard R) (A.length - 1))
          (if A.length - 2 ≤ maskCard R - 1 then Int.ofNat (maskCard R + (A.length - 2) * (maskCard R - (A.length - 2))) else 0)).2
          ((icAtoms A).length - 1) ha_idx_lt
        have ha_succ : (icAtoms A).length - 1 + 1 = (icAtoms A).length := by omega
        have hb_eq : A.length - 1 - (icAtoms A).length = (icRank2 A).length := by omega
        rw [ha_succ, hb_eq] at hle_aux
        have haux_def : sigmaH3IcUbAux (maskCard R) (icRank2 A).length (icAtoms A).length =
            natFoldMax (sigmaH3Term (maskCard R) (icRank2 A).length (icAtoms A).length)
              (Nat.min (icRank2 A).length (maskCard R - 1) + 1) 0 := by
          unfold sigmaH3IcUbAux
          have hne1 : ((icAtoms A).length == 1) = false := by simp [beq_eq_false_iff_ne]; omega
          simp [hne1]
        rw [haux_def] at hle_aux
        by_cases hb0 : (icRank2 A).length = 0
        · have hsum := ha20 ha_ge2 hb0
          have h0_mem := (le_natFoldMax (sigmaH3Term (maskCard R) (icRank2 A).length (icAtoms A).length)
            (Nat.min (icRank2 A).length (maskCard R - 1) + 1) 0).2 0 (by omega)
          have hterm0 : sigmaH3Term (maskCard R) (icRank2 A).length (icAtoms A).length 0 = Int.ofNat (maskCard R) := by
            unfold sigmaH3Term
            dsimp only
            have hm_le : ¬ (maskCard R ≤ Nat.max 0 ((icAtoms A).length - 1)) := by
              have : Nat.max 0 ((icAtoms A).length - 1) = (icAtoms A).length - 1 := Nat.zero_max _
              rw [this]; omega
            simp only [hm_le, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
            have hz_min : Nat.min 0 (List.length (icRank2 A) + 1 - 0) = 0 := Nat.zero_min _
            rw [hz_min, Nat.zero_mul, Nat.add_zero]
          rw [hterm0] at h0_mem
          exact Int.le_trans (Int.ofNat_le.mpr hsum) (Int.le_trans h0_mem hle_aux)
        · have hb1 : (icRank2 A).length ≥ 1 := by omega
          obtain ⟨d1, s1, hd1_pos, hd1_ub, hd1_r1, hs1_pos, hs1_ub, hsum⟩ := ha21 ha_ge2 hb1
          have hd1_lt : d1 < Nat.min (icRank2 A).length (maskCard R - 1) + 1 := by
            simp only [Nat.min_def]; split <;> omega
          have hd1_mem := (le_natFoldMax (sigmaH3Term (maskCard R) (icRank2 A).length (icAtoms A).length)
            (Nat.min (icRank2 A).length (maskCard R - 1) + 1) 0).2 d1 hd1_lt
          have hterm : sigmaH3Term (maskCard R) (icRank2 A).length (icAtoms A).length d1 =
              Int.ofNat (maskCard R + d1 * (maskCard R - Nat.max d1 ((icAtoms A).length - 1)) +
                Nat.min d1 ((icRank2 A).length + 1 - d1) * (maskCard R - (maskCard R - Nat.max d1 ((icAtoms A).length - 1)))) := by
            unfold sigmaH3Term
            dsimp only
            have hm_le : ¬ (maskCard R ≤ Nat.max d1 ((icAtoms A).length - 1)) := by
              simp only [Nat.max_def]; split <;> omega
            simp only [hm_le, ↓reduceIte]
          rw [hterm] at hd1_mem
          let s1Max := maskCard R - Nat.max d1 ((icAtoms A).length - 1)
          let d2 := Nat.min d1 ((icRank2 A).length + 1 - d1)
          have hd2_le_d1 : d2 ≤ d1 := Nat.min_le_left _ _
          have hs1_le_max : s1 ≤ s1Max := by dsimp [s1Max]; exact hs1_ub
          have hs1max_le_r : s1Max ≤ maskCard R := Nat.sub_le _ _
          have h1 : d1 * s1 + d2 * (maskCard R - s1) = (d1 - d2) * s1 + d2 * maskCard R := by
            have : d1 = (d1 - d2) + d2 := by omega
            have : maskCard R = (maskCard R - s1) + s1 := by omega
            grind
          have h2 : d1 * s1Max + d2 * (maskCard R - s1Max) = (d1 - d2) * s1Max + d2 * maskCard R := by
            have : d1 = (d1 - d2) + d2 := by omega
            have : maskCard R = (maskCard R - s1Max) + s1Max := by omega
            grind
          have hmul : (d1 - d2) * s1 ≤ (d1 - d2) * s1Max := Nat.mul_le_mul_left (d1 - d2) hs1_le_max
          have hnat_fin : barSum A ≤
              maskCard R + d1 * (maskCard R - Nat.max d1 ((icAtoms A).length - 1)) +
                Nat.min d1 ((icRank2 A).length + 1 - d1) * (maskCard R - (maskCard R - Nat.max d1 ((icAtoms A).length - 1))) := by
            dsimp only [s1Max, d2] at h1 h2 hmul ⊢
            omega
          exact Int.le_trans (Int.ofNat_le.mpr hnat_fin) (Int.le_trans hd1_mem hle_aux)

theorem lem_p3_p0_bound {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH2 : HeightAtMost A 2) :
    barSum A ≤ maskCard R := by
  have hA2_empty : icRank2 A = [] := by
    cases h : icRank2 A with
    | nil => rfl
    | cons B _ =>
      exfalso
      have hB : B ∈ icRank2 A := by rw [h]; simp
      have hB' := mem_icRank2_iff.mp hB
      obtain ⟨X, hX, hXB⟩ := ic_rank2_contains_atom hB
      have hX' := mem_icAtoms_iff.mp hX
      have hch : StrictChain [0, X, B] :=
        StrictChain.cons (strictSubsetMask_zero hX'.2.1) (StrictChain.cons hXB (StrictChain.singleton B))
      have hc : ∀ m ∈ [0, X, B], m ∈ A := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm; · exact h0
        rcases List.mem_cons.mp hm with rfl | hm; · exact hX'.1
        simp at hm; subst hm; exact hB'.1
      have := hH2 _ hc hch; simp at this
  have hpart := (ic_partition hnd h0).2
  rw [hA2_empty] at hpart
  have hdisj : ∀ X ∈ icAtoms A, ∀ Y ∈ icAtoms A, X ≠ Y → (X &&& Y) = 0 :=
    fun X hX Y hY => ic_atoms_disjoint hic hX hY
  have hsum := pairwise_disjoint_masks_sum_le (icAtoms A) R (hnd.filter _)
    (fun X hX => hsub X (mem_icAtoms_iff.mp hX).1) hdisj
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hpart
  omega

/-! ## Section 5: Pairs, Private-Pair Bound (`lem_private_pair_bound`), and N35b (`prop_p3_n35b`) -/

def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

theorem length_pairsOf {α : Type} (L : List α) :
    2 * (pairsOf L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    simp only [pairsOf, List.length_append, List.length_map, List.length_cons]
    cases xs with
    | nil => simp [pairsOf]
    | cons y ys =>
      have hlen : (y :: ys).length = ys.length + 1 := rfl
      rw [hlen, Nat.add_sub_cancel] at ih ⊢
      grind

theorem mem_pairsOf_ne {α : Type} {L : List α} (hnd : L.Nodup) :
    ∀ {p : α × α}, p ∈ pairsOf L → p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 ≠ p.2 := by
  induction L with
  | nil => intro p hp; simp [pairsOf] at hp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    intro p hp
    simp only [pairsOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩ | htl
    · exact ⟨by simp, by simp [hy], fun heq => hnd'.1 (by dsimp only at heq; subst heq; exact hy)⟩
    · have hr := ih hnd'.2 htl
      exact ⟨by simp [hr.1], by simp [hr.2.1], hr.2.2⟩

theorem pairsOf_nodup {α : Type} {L : List α} (hnd : L.Nodup) : (pairsOf L).Nodup := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [pairsOf]
    rw [List.nodup_append]
    refine ⟨?_, ih hnd'.2, ?_⟩
    · exact nodup_map_of_injOn hnd'.2 fun a _ b _ heq => (Prod.mk.injEq x a x b).mp heq |>.2
    · intro p hp1 q hp2 heq; subst heq
      rw [List.mem_map] at hp1
      rcases hp1 with ⟨y, _, rfl⟩
      have hmem := (mem_pairsOf_ne hnd'.2 hp2).1
      exact hnd'.1 hmem

theorem mem_pairsOf_or_swap {α : Type} {L : List α} (hnd : L.Nodup) :
    ∀ {x y : α}, x ∈ L → y ∈ L → x ≠ y → (x, y) ∈ pairsOf L ∨ (y, x) ∈ pairsOf L := by
  induction L with
  | nil => intro x _ hx; simp at hx
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    intro x y hx hy hne
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · exact False.elim (hne rfl)
    · left; simp only [pairsOf, List.mem_append, List.mem_map]; exact Or.inl ⟨y, hyt, rfl⟩
    · right; simp only [pairsOf, List.mem_append, List.mem_map]; exact Or.inl ⟨x, hxt, rfl⟩
    · rcases ih hnd'.2 hxt hyt hne with h1 | h2
      · left; simp only [pairsOf, List.mem_append]; exact Or.inr h1
      · right; simp only [pairsOf, List.mem_append]; exact Or.inr h2

theorem pairsOf_filter {α : Type} (L : List α) (q : α → Bool) :
    (pairsOf L).filter (fun p => q p.1 && q p.2) = pairsOf (L.filter q) := by
  induction L with
  | nil => simp [pairsOf]
  | cons x xs ih =>
    simp only [pairsOf, List.filter_append, List.filter_cons]
    cases hx : q x with
    | false =>
      have hf0 : (List.map (fun y => (x, y)) xs).filter (fun p => q p.1 && q p.2) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rw [List.mem_map] at hp; rcases hp with ⟨y, _, rfl⟩
        simp [hx]
      rw [hf0, List.nil_append, ih]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte, pairsOf]
      rw [List.filter_map]
      have hf : List.filter ((fun p : α × α => q p.1 && q p.2) ∘ fun y => (x, y)) xs = xs.filter q := by
        apply List.filter_congr; intro y _; simp [hx]
      rw [hf, ih]

private def prodList (L1 L2 : List Nat) : List (Nat × Nat) :=
  match L1 with
  | [] => []
  | u :: us => L2.map (fun v => (u, v)) ++ prodList us L2

private theorem length_prodList (L1 L2 : List Nat) :
    (prodList L1 L2).length = L1.length * L2.length := by
  induction L1 with
  | nil => simp [prodList]
  | cons u us ih =>
    simp only [prodList, List.length_append, List.length_map, List.length_cons, ih]
    grind

private theorem mem_prodList {L1 L2 : List Nat} {p : Nat × Nat} :
    p ∈ prodList L1 L2 ↔ p.1 ∈ L1 ∧ p.2 ∈ L2 := by
  induction L1 with
  | nil => simp [prodList]
  | cons u us ih =>
    simp only [prodList, List.mem_append, List.mem_map, List.mem_cons, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, hv⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨(rfl | h1), h2⟩
      · exact Or.inl ⟨p.2, h2, by cases p; rfl⟩
      · exact Or.inr ⟨h1, h2⟩

private theorem nodup_prodList {L1 L2 : List Nat} (h1 : L1.Nodup) (h2 : L2.Nodup) :
    (prodList L1 L2).Nodup := by
  induction L1 with
  | nil => simp [prodList]
  | cons u us ih =>
    have h1' := List.nodup_cons.mp h1
    simp only [prodList]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_injOn h2 (fun a _ b _ heq => (Prod.mk.injEq u a u b).mp heq |>.2), ih h1'.2, ?_⟩
    intro p hp1 q hp2 heq; subst heq
    rw [List.mem_map] at hp1; rcases hp1 with ⟨v, _, rfl⟩
    exact h1'.1 (mem_prodList.mp hp2).1

private theorem sum_disjoint_filter_le {α β : Type} [DecidableEq β]
    (keys : List α) (univ : List β) (hnd : univ.Nodup) (pred : α → β → Bool)
    (hdisj : ∀ a1 ∈ keys, ∀ a2 ∈ keys, a1 ≠ a2 → ∀ b ∈ univ, pred a1 b = true → pred a2 b = true → False)
    (hk_nd : keys.Nodup) :
    (keys.map (fun a => (univ.filter (pred a)).length)).sum ≤ univ.length := by
  induction keys generalizing univ with
  | nil => simp
  | cons a ks ih =>
    have hk' := List.nodup_cons.mp hk_nd
    let rest := univ.filter (fun b => !pred a b)
    have hsp := length_filter_add_not univ (pred a)
    have hsub : ∀ k ∈ ks, (univ.filter (pred k)).length ≤ (rest.filter (pred k)).length := by
      intro k hk
      apply nodup_length_le_of_subset (hnd.filter _)
      intro b hb
      have hb' := List.mem_filter.mp hb
      have hne : a ≠ k := fun heq => hk'.1 (heq ▸ hk)
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hb'.1, ?_⟩, hb'.2⟩
      cases ha : pred a b with
      | false => rfl
      | true => exact False.elim (hdisj a (by simp) k (by simp [hk]) hne b hb'.1 ha hb'.2)
    have hrec := ih rest (hnd.filter _)
      (fun a1 ha1 a2 ha2 hne b hb => hdisj a1 (by simp [ha1]) a2 (by simp [ha2]) hne b (List.mem_filter.mp hb).1)
      hk'.2
    have hle_sum : ∀ ls : List α,
        (∀ k ∈ ls, (univ.filter (pred k)).length ≤ (rest.filter (pred k)).length) →
        (ls.map (fun k => (univ.filter (pred k)).length)).sum ≤
        (ls.map (fun k => (rest.filter (pred k)).length)).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons l lt ihk =>
        simp only [List.map_cons, List.sum_cons]
        have hl1 := hls l (by simp)
        have hlt := ihk (fun x hx => hls x (by simp [hx]))
        omega
    have hle_ks := hle_sum ks hsub
    simp only [List.map_cons, List.sum_cons]
    dsimp only [rest] at hrec hle_ks
    omega

def c2Pairs (A : Family) (R : Nat) : List (Nat × Nat) :=
  (pairsOf (maskElems R)).filter (fun p => A.any (fun D => (D != 0) && memBit p.1 D && memBit p.2 D))

def c2Count (A : Family) (R : Nat) : Nat :=
  (c2Pairs A R).length

private def isPrivPair (A : Family) (D : Nat) (p : Nat × Nat) : Bool :=
  memBit p.1 D && memBit p.2 D &&
    !(A.any (fun E => (E != 0) && strictSubsetMask E D && memBit p.1 E && memBit p.2 E))

theorem lem_private_pair_bound {R : Nat} {A : Family}
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH3 : HeightAtMost A 3) :
    barSum A ≤ (A.length - 1) + c2Count A R := by
  let Anz := A.filter (· != 0)
  have hAnz_nd : Anz.Nodup := hnd.filter _
  have hpart := ic_partition hnd h0
  have hAnz_len : Anz.length = A.length - 1 := by
    have hsp := length_filter_add_not A (· != 0)
    have h0' : A.filter (fun D => !(D != 0)) = [0] :=
      nodup_filter_eq_singleton hnd h0 (fun D => !(D != 0)) (fun y => by simp)
    rw [h0', List.length_singleton] at hsp
    dsimp [Anz]; omega
  have hAnz_sum : (Anz.map maskCard).sum = barSum A := by
    have hsp := sum_filter_add_not A (· != 0) maskCard
    have h0' : A.filter (fun D => !(D != 0)) = [0] :=
      nodup_filter_eq_singleton hnd h0 (fun D => !(D != 0)) (fun y => by simp)
    rw [h0', List.map_singleton, List.sum_singleton, maskCard_zero, Nat.add_zero] at hsp
    unfold barSum; exact hsp
  let univ := c2Pairs A R
  have huniv_nd : univ.Nodup := (pairsOf_nodup (maskElems_nodup R)).filter _
  have hdisj_priv : ∀ D1 ∈ Anz, ∀ D2 ∈ Anz, D1 ≠ D2 → ∀ p ∈ univ,
      isPrivPair A D1 p = true → isPrivPair A D2 p = true → False := by
    intro D1 h1 D2 h2 hne p _ hp1 hp2
    have h1' := List.mem_filter.mp h1
    have h2' := List.mem_filter.mp h2
    have hD1_ne0 : D1 ≠ 0 := by simpa using h1'.2
    have hD2_ne0 : D2 ≠ 0 := by simpa using h2'.2
    simp only [isPrivPair, Bool.and_eq_true, Bool.not_eq_true'] at hp1 hp2
    rcases hp1 with ⟨⟨hp11, hp12⟩, hno1⟩
    rcases hp2 with ⟨⟨hp21, hp22⟩, hno2⟩
    let E := D1 &&& D2
    have hE_mem : E ∈ A := hic D1 h1'.1 D2 h2'.1
    have hE_p1 : memBit p.1 E = true := by rw [memBit_and, hp11, hp21]; rfl
    have hE_p2 : memBit p.2 E = true := by rw [memBit_and, hp12, hp22]; rfl
    have hE_ne0 : E ≠ 0 := fun h0' => by rw [h0', memBit_zero] at hE_p1; cases hE_p1
    by_cases hE1 : E = D1
    · have hst12 : strictSubsetMask D1 D2 = true :=
        strictSubsetMask_iff.mpr ⟨hne, hE1 ▸ subsetMask_and_right D1 D2⟩
      rw [Bool.eq_false_iff] at hno2
      exact hno2 (List.any_eq_true.mpr ⟨D1, h1'.1, by simp [hD1_ne0, hst12, hp11, hp12]⟩)
    · have hstE1 : strictSubsetMask E D1 = true :=
        strictSubsetMask_iff.mpr ⟨hE1, subsetMask_and_left D1 D2⟩
      rw [Bool.eq_false_iff] at hno1
      exact hno1 (List.any_eq_true.mpr ⟨E, hE_mem, by simp [hE_ne0, hstE1, hE_p1, hE_p2]⟩)
  have hsum_le_c2 := sum_disjoint_filter_le Anz univ huniv_nd (isPrivPair A) hdisj_priv hAnz_nd
  have hpriv_lb : ∀ D ∈ Anz, maskCard D - 1 ≤ (univ.filter (isPrivPair A D)).length := by
    intro D hD
    have hD' := List.mem_filter.mp hD
    have hDA : D ∈ A := hD'.1
    have hD0 : D ≠ 0 := by simpa using hD'.2
    have hDR : subsetMask D R = true := hsub D hDA
    let RD := (maskElems R).filter (fun u => memBit u D)
    have hRD_nd : RD.Nodup := (maskElems_nodup R).filter _
    have hRD_len : RD.length = maskCard D := by
      unfold maskCard
      apply nodup_length_eq_of_iff hRD_nd (maskElems_nodup D)
      intro u; rw [List.mem_filter, mem_maskElems, mem_maskElems]
      exact ⟨fun h => h.2, fun hu => ⟨subsetMask_iff.mp hDR u hu, hu⟩⟩
    have hRD_ne : RD ≠ [] := by
      intro hem; rw [hem, List.length_nil] at hRD_len
      have := maskCard_pos_iff.mpr hD0; omega
    have hin_univ : ∀ p ∈ pairsOf RD,
        !(A.any (fun E => (E != 0) && strictSubsetMask E D && memBit p.1 E && memBit p.2 E)) = true →
        p ∈ univ.filter (isPrivPair A D) := by
      intro p hp_pair hpriv_b
      have h1 : p ∈ pairsOf (maskElems R) := by
        rw [← pairsOf_filter] at hp_pair
        exact (List.mem_filter.mp hp_pair).1
      have hp_D : memBit p.1 D = true ∧ memBit p.2 D = true := by
        rw [← pairsOf_filter] at hp_pair
        have := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hp_pair).2
        exact this
      have hp_u : p ∈ univ := List.mem_filter.mpr ⟨h1, List.any_eq_true.mpr ⟨D, hDA, by simp [hD0, hp_D.1, hp_D.2]⟩⟩
      have hfa : (A.any fun E => (E != 0) && strictSubsetMask E D && memBit p.1 E && memBit p.2 E) = false := by
        simpa using hpriv_b
      exact List.mem_filter.mpr ⟨hp_u, by dsimp [isPrivPair]; rw [hp_D.1, hp_D.2, hfa]; rfl⟩
    by_cases hex_y : ∃ y ∈ RD, ∀ E ∈ A, E ≠ 0 → strictSubsetMask E D = true → memBit y E = false
    · rcases hex_y with ⟨y, hyRD, hy_no⟩
      let others := RD.filter (· != y)
      have hoth_len : others.length = maskCard D - 1 := by
        have hsp := length_filter_add_not RD (· != y)
        have h1 : RD.filter (fun z => !(z != y)) = [y] :=
          nodup_filter_eq_singleton hRD_nd hyRD (fun z => !(z != y)) (fun z => by simp)
        rw [h1, List.length_singleton] at hsp
        dsimp [others]; omega
      let mapfn : Nat → Nat × Nat := fun z => if (y, z) ∈ pairsOf RD then (y, z) else (z, y)
      have hle := card_le_of_injOn (A := others) (B := univ.filter (isPrivPair A D)) mapfn (hRD_nd.filter _)
        (fun z hz => by
          have hz' := List.mem_filter.mp hz
          have hzRD : z ∈ RD := hz'.1
          have hzy : y ≠ z := fun heq => by have hz2 := hz'.2; simp [heq] at hz2
          have hpair : mapfn z ∈ pairsOf RD := by
            dsimp only [mapfn]
            split
            · assumption
            · exact (mem_pairsOf_or_swap hRD_nd hyRD hzRD hzy).elim (fun h => absurd h (by assumption)) id
          refine hin_univ (mapfn z) hpair ?_
          have hno_hit : (A.any fun E => (E != 0) && strictSubsetMask E D && memBit (mapfn z).1 E && memBit (mapfn z).2 E) = false := by
            rw [Bool.eq_false_iff]
            intro hhex
            rcases List.any_eq_true.mp hhex with ⟨E, hEA, hEb⟩
            simp only [Bool.and_eq_true, bne_iff_ne] at hEb
            rcases hEb with ⟨⟨⟨hE0, hED⟩, hp1⟩, hp2⟩
            have hyE : memBit y E = true := by
              by_cases hc : (y, z) ∈ pairsOf RD <;> simp only [mapfn, hc, ↓reduceIte] at hp1 hp2
              · exact hp1
              · exact hp2
            have hbad := hy_no E hEA hE0 hED
            rw [hyE] at hbad; cases hbad
          simp [hno_hit])
        (fun z1 hz1 z2 hz2 heq => by
          have h1' := List.mem_filter.mp hz1
          have h2' := List.mem_filter.mp hz2
          have h1ne : z1 ≠ y := by simpa using h1'.2
          have h2ne : z2 ≠ y := by simpa using h2'.2
          dsimp only [mapfn] at heq
          split at heq <;> split at heq <;> simp only [Prod.mk.injEq] at heq
          · exact heq.2
          · exact False.elim (h1ne heq.2)
          · exact False.elim (h1ne heq.1)
          · exact heq.1)
      omega
    · have hall_cov : ∀ y ∈ RD, ∃ E ∈ A, E ≠ 0 ∧ strictSubsetMask E D = true ∧ memBit y E = true := by
        intro y hy
        exact Classical.byContradiction fun hnone => hex_y ⟨y, hy, fun E hEA hE0 hED =>
          Classical.byContradiction fun hny => hnone ⟨E, hEA, hE0, hED,
            by cases hb : memBit y E <;> simp [hb] at hny ⊢⟩⟩
      obtain ⟨y0, hy0RD⟩ := List.exists_mem_of_ne_nil RD hRD_ne
      rcases hall_cov y0 hy0RD with ⟨E0, hE0A, hE0_ne0, hE0D, hy0E0⟩
      have hE0_at : E0 ∈ icAtoms A := by
        exact Classical.byContradiction fun hnot => by
          have hE0_r2 : E0 ∈ icRank2 A := mem_icRank2_iff.mpr ⟨hE0A, hE0_ne0, hnot⟩
          obtain ⟨X, hX, hXE0⟩ := ic_rank2_contains_atom hE0_r2
          have hX' := mem_icAtoms_iff.mp hX
          have hch : StrictChain [0, X, E0, D] :=
            StrictChain.cons (strictSubsetMask_zero hX'.2.1)
              (StrictChain.cons hXE0 (StrictChain.cons hE0D (StrictChain.singleton D)))
          have hc : ∀ m ∈ [0, X, E0, D], m ∈ A := by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | hm; · exact h0
            rcases List.mem_cons.mp hm with rfl | hm; · exact hX'.1
            rcases List.mem_cons.mp hm with rfl | hm; · exact hE0A
            simp at hm; subst hm; exact hDA
          have := hH3 _ hc hch; simp at this
      let L1 := RD.filter (fun u => memBit u E0)
      let L2 := RD.filter (fun u => !memBit u E0)
      have hL1_pos : L1.length ≥ 1 :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hy0RD, hy0E0⟩)
      have hL2_pos : L2.length ≥ 1 := by
        have hsdiff_ne0 : sdiffMask D E0 ≠ 0 := fun h0' =>
          (strictSubsetMask_iff.mp hE0D).1 (subsetMask_antisymm (strictSubsetMask_iff.mp hE0D).2
            (subsetMask_iff.mpr fun z hz => by
              cases hze : memBit z E0 with
              | true => rfl
              | false =>
                have := congrArg (memBit z) h0'
                rw [memBit_sdiffMask, hz, hze, memBit_zero] at this; cases this))
        obtain ⟨w0, hw0_mem⟩ := List.exists_mem_of_ne_nil (maskElems (sdiffMask D E0)) (by
          intro hem; have := maskCard_pos_iff.mpr hsdiff_ne0; unfold maskCard at this; rw [hem, List.length_nil] at this; omega)
        have hw0 : memBit w0 (sdiffMask D E0) = true := mem_maskElems.mp hw0_mem
        rw [memBit_sdiffMask, Bool.and_eq_true, Bool.not_eq_true'] at hw0
        have hw0R : memBit w0 R = true := subsetMask_iff.mp hDR w0 hw0.1
        have hw0RD : w0 ∈ RD := List.mem_filter.mpr ⟨mem_maskElems.mpr hw0R, hw0.1⟩
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hw0RD, by simp [hw0.2]⟩)
      have hL12_sum : L1.length + L2.length = maskCard D := by
        have hsp := length_filter_add_not RD (fun u => memBit u E0)
        dsimp [L1, L2]; omega
      have hprod_ge : maskCard D - 1 ≤ L1.length * L2.length := by
        have hx : L1.length = (L1.length - 1) + 1 := by omega
        have hy : L2.length = (L2.length - 1) + 1 := by omega
        rw [hx, hy]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      let mapuv : Nat × Nat → Nat × Nat :=
        fun p => if (p.1, p.2) ∈ pairsOf RD then (p.1, p.2) else (p.2, p.1)
      have hle_p := card_le_of_injOn (A := prodList L1 L2) (B := univ.filter (isPrivPair A D)) mapuv
        (nodup_prodList (hRD_nd.filter _) (hRD_nd.filter _))
        (fun ⟨u, v⟩ huv => by
          obtain ⟨hu1, hv2⟩ := mem_prodList.mp huv
          have hu' := List.mem_filter.mp hu1
          have hv' := List.mem_filter.mp hv2
          have huv_ne : u ≠ v := fun heq => by
            have hu2 := hu'.2; have hv2' := hv'.2
            dsimp only [Prod.fst, Prod.snd] at hu2 hv2'
            subst heq; rw [hu2] at hv2'; cases hv2'
          have hpair : mapuv (u, v) ∈ pairsOf RD := by
            dsimp only [mapuv]
            split
            · assumption
            · exact (mem_pairsOf_or_swap hRD_nd hu'.1 hv'.1 huv_ne).elim (fun h => absurd h (by assumption)) id
          refine hin_univ (mapuv (u, v)) hpair ?_
          have hno_hit : (A.any fun E => (E != 0) && strictSubsetMask E D && memBit (mapuv (u, v)).1 E && memBit (mapuv (u, v)).2 E) = false := by
            rw [Bool.eq_false_iff]
            intro hhex
            rcases List.any_eq_true.mp hhex with ⟨E, hEA, hEb⟩
            simp only [Bool.and_eq_true, bne_iff_ne] at hEb
            rcases hEb with ⟨⟨⟨hE0', hED⟩, hp1⟩, hp2⟩
            have hE_at : E ∈ icAtoms A := Classical.byContradiction fun hnot => by
              have hE_r2 : E ∈ icRank2 A := mem_icRank2_iff.mpr ⟨hEA, hE0', hnot⟩
              obtain ⟨X, hX, hXE⟩ := ic_rank2_contains_atom hE_r2
              have hX' := mem_icAtoms_iff.mp hX
              have hch : StrictChain [0, X, E, D] :=
                StrictChain.cons (strictSubsetMask_zero hX'.2.1)
                  (StrictChain.cons hXE (StrictChain.cons hED (StrictChain.singleton D)))
              have hc : ∀ m ∈ [0, X, E, D], m ∈ A := by
                intro m hm
                rcases List.mem_cons.mp hm with rfl | hm; · exact h0
                rcases List.mem_cons.mp hm with rfl | hm; · exact hX'.1
                rcases List.mem_cons.mp hm with rfl | hm; · exact hEA
                simp at hm; subst hm; exact hDA
              have := hH3 _ hc hch; simp at this
            have huv_E : memBit u E = true ∧ memBit v E = true := by
              by_cases hc : (u, v) ∈ pairsOf RD <;> simp only [mapuv, hc, ↓reduceIte] at hp1 hp2
              · exact ⟨hp1, hp2⟩
              · exact ⟨hp2, hp1⟩
            by_cases hEE0 : E = E0
            · subst hEE0; rw [huv_E.2] at hv'; cases hv'.2
            · have h0'' := ic_atoms_disjoint hic hE_at hE0_at hEE0
              have hbit := congrArg (memBit u) h0''
              rw [memBit_and, huv_E.1, hu'.2, memBit_zero] at hbit; cases hbit
          simp [hno_hit])
        (fun ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq => by
          obtain ⟨hu1, hv1⟩ := mem_prodList.mp h1
          obtain ⟨hu2, hv2⟩ := mem_prodList.mp h2
          have hu1' := (List.mem_filter.mp hu1).2
          have hv1' := (List.mem_filter.mp hv1).2
          have hu2' := (List.mem_filter.mp hu2).2
          have hv2' := (List.mem_filter.mp hv2).2
          dsimp only [mapuv] at heq
          split at heq <;> split at heq <;> simp only [Prod.mk.injEq] at heq
          · rw [heq.1, heq.2]
          · exfalso; rw [heq.1] at hu1'; rw [hu1'] at hv2'; cases hv2'
          · exfalso; rw [heq.1] at hv1'; rw [hu2'] at hv1'; cases hv1'
          · rw [heq.1, heq.2])
      rw [length_prodList] at hle_p
      omega
  have hsum_lb : (Anz.map (fun D => maskCard D - 1)).sum ≤
      (Anz.map (fun D => (univ.filter (isPrivPair A D)).length)).sum := by
    have hgen : ∀ ls : List Nat, (∀ D ∈ ls, maskCard D - 1 ≤ (univ.filter (isPrivPair A D)).length) →
        (ls.map (fun D => maskCard D - 1)).sum ≤ (ls.map (fun D => (univ.filter (isPrivPair A D)).length)).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons d dt ih =>
        simp only [List.map_cons, List.sum_cons]
        have hd := hls d (by simp)
        have ht := ih (fun x hx => hls x (by simp [hx]))
        omega
    exact hgen Anz hpriv_lb
  have hsum_rel : (Anz.map (fun D => maskCard D - 1)).sum + Anz.length = (Anz.map maskCard).sum := by
    have hge1 : ∀ D ∈ Anz, 1 ≤ maskCard D := fun D hD =>
      maskCard_pos_iff.mpr (by simpa [Anz] using (List.mem_filter.mp hD).2)
    have hgen : ∀ ls : List Nat, (∀ D ∈ ls, 1 ≤ maskCard D) →
        (ls.map (fun D => maskCard D - 1)).sum + ls.length = (ls.map maskCard).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons d dt ih =>
        have hd1 := hls d (by simp)
        have ht := ih (fun x hx => hls x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    exact hgen Anz hge1
  unfold c2Count
  dsimp only [univ] at hsum_le_c2 hsum_lb
  omega

theorem prop_p3_n35b {R : Nat} {A : Family} (cbar : Nat → Nat)
    (hr : maskCard R ≥ 1)
    (hnd : A.Nodup) (h0 : 0 ∈ A) (hic : IntersectionClosed A)
    (hsub : ∀ D ∈ A, subsetMask D R = true) (hH3 : HeightAtMost A 3)
    (hcbar_mem : ∀ u, memBit u R = true → cbar u ∈ A)
    (hcbar_hit : ∀ u, memBit u R = true → memBit u (cbar u) = true)
    (hcbar_min : ∀ u D, memBit u R = true → D ∈ A → memBit u D = true → subsetMask (cbar u) D = true)
    (hcbar_inj : ∀ u v, memBit u R = true → memBit v R = true → cbar u = cbar v → u = v) :
    let a := (icAtoms A).length
    let b := (icRank2 A).length
    let S := barSum A - maskCard R
    1 ≤ a ∧ a ≤ maskCard R ∧ A.length = 1 + a + b ∧
    maskCard R - a ≤ b ∧ b ≤ a * (a - 1) / 2 + (maskCard R - a) ∧
    barSum A = maskCard R + S ∧ (b = 0 → S = 0) ∧ S ≤ a * b ∧
    (2 * Int.ofNat S - Int.ofNat b) * (2 * Int.ofNat S - Int.ofNat b) ≤
      Int.ofNat (b * b + 4 * a * (a - 1) * b) ∧
    Int.ofNat (barSum A) ≤ sigmaTopFiberUb (maskCard R) A.length := by
  intro a b S
  obtain ⟨hpart_len, hpart_sum⟩ := ic_partition hnd h0
  have hA1_nd : (icAtoms A).Nodup := hnd.filter _
  have hA2_nd : (icRank2 A).Nodup := hnd.filter _
  have hA1_sub : ∀ X ∈ icAtoms A, subsetMask X R = true := fun X hX => hsub X (mem_icAtoms_iff.mp hX).1
  have hA1_disj : ∀ X ∈ icAtoms A, ∀ Y ∈ icAtoms A, X ≠ Y → (X &&& Y) = 0 :=
    fun X hX Y hY hne => ic_atoms_disjoint hic hX hY hne
  have har : a ≤ maskCard R :=
    pairwise_disjoint_masks_le (icAtoms A) R hA1_nd (fun X hX => (mem_icAtoms_iff.mp hX).2.1) hA1_sub hA1_disj
  have ha1 : 1 ≤ a := by
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil (maskElems R) (by
      intro hem; unfold maskCard at hr; rw [hem, List.length_nil] at hr; omega)
    have hu0R : memBit u0 R = true := mem_maskElems.mp hu0
    have hc_mem := hcbar_mem u0 hu0R
    have hc_hit := hcbar_hit u0 hu0R
    have hc_ne0 : cbar u0 ≠ 0 := fun h => by rw [h, memBit_zero] at hc_hit; cases hc_hit
    by_cases hca : cbar u0 ∈ icAtoms A
    · exact List.length_pos_of_mem hca
    · have hcr2 : cbar u0 ∈ icRank2 A := mem_icRank2_iff.mpr ⟨hc_mem, hc_ne0, hca⟩
      obtain ⟨X, hX, _⟩ := ic_rank2_contains_atom hcr2
      exact List.length_pos_of_mem hX
  have hAt_card1 : ∀ X ∈ icAtoms A, maskCard X = 1 := by
    intro X hX
    have hX' := mem_icAtoms_iff.mp hX
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil (maskElems X) (by
      intro hem; have := maskCard_pos_iff.mpr hX'.2.1; unfold maskCard at this; rw [hem, List.length_nil] at this; omega)
    have huX : memBit u X = true := mem_maskElems.mp hu
    have huR : memBit u R = true := subsetMask_iff.mp (hsub X hX'.1) u huX
    have hcu_mem := hcbar_mem u huR
    have hcu_hit := hcbar_hit u huR
    have hcu_ne0 : cbar u ≠ 0 := fun h => by rw [h, memBit_zero] at hcu_hit; cases hcu_hit
    have hcuX : cbar u = X := hX'.2.2 (cbar u) hcu_mem hcu_ne0 (hcbar_min u X huR hX'.1 huX)
    unfold maskCard
    have hall_u : ∀ v ∈ maskElems X, v = u := fun v hv => by
      have hvX : memBit v X = true := mem_maskElems.mp hv
      have hvR := subsetMask_iff.mp (hsub X hX'.1) v hvX
      have hcv_mem := hcbar_mem v hvR
      have hcv_hit := hcbar_hit v hvR
      have hcv_ne0 : cbar v ≠ 0 := fun h => by rw [h, memBit_zero] at hcv_hit; cases hcv_hit
      have hcvX : cbar v = X := hX'.2.2 (cbar v) hcv_mem hcv_ne0 (hcbar_min v X hvR hX'.1 hvX)
      exact hcbar_inj v u hvR huR (hcvX.trans hcuX.symm)
    have hm_eq : maskElems X = [u] := by
      cases hms : maskElems X with
      | nil => rw [hms] at hu; cases hu
      | cons x xs =>
        have hx : x = u := hall_u x (by rw [hms]; simp)
        subst hx
        cases xs with
        | nil => rfl
        | cons y _ =>
          exfalso
          have hy : y = x := hall_u y (by rw [hms]; simp)
          exact (List.nodup_cons.mp (hms ▸ maskElems_nodup X)).1 (by simp [hy])
    rw [hm_eq, List.length_singleton]
  have hAt_singleton : ∀ X ∈ icAtoms A, ∃ u, memBit u R = true ∧ X = 1 <<< u := by
    intro X hX
    have hc1 := hAt_card1 X hX
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil (maskElems X) (by
      intro hem; unfold maskCard at hc1; rw [hem, List.length_nil] at hc1; omega)
    have huX : memBit u X = true := mem_maskElems.mp hu
    have huR : memBit u R = true := subsetMask_iff.mp (hA1_sub X hX) u huX
    have hsub1 : subsetMask (1 <<< u) X = true := subsetMask_iff.mpr fun z hz => by
      rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact huX
    have heq1 : (1 <<< u) = X := Classical.byContradiction fun hne => by
      have hlt := maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hne, hsub1⟩)
      rw [maskCard_one_shiftLeft] at hlt; omega
    exact ⟨u, huR, heq1.symm⟩
  let W := unionAll (icAtoms A)
  have hWR : subsetMask W R = true := (unionAll_subset_iff).mpr hA1_sub
  have hW_card : maskCard W = a := by
    unfold maskCard
    have hbij := nodup_length_eq_of_iff
      (nodup_map_of_injOn (f := fun u => 1 <<< u) (maskElems_nodup W) (fun u _ v _ heq => by
        have hbit := congrArg (memBit u) heq
        rw [memBit_one_shiftLeft, memBit_one_shiftLeft] at hbit
        simp at hbit; exact hbit))
      hA1_nd
    rw [List.length_map] at hbij
    apply hbij
    intro X
    rw [List.mem_map]
    constructor
    · rintro ⟨u, huW, rfl⟩
      have huW' : memBit u W = true := mem_maskElems.mp huW
      rw [memBit_unionAll, List.any_eq_true] at huW'
      rcases huW' with ⟨Y, hY, huY⟩
      rcases hAt_singleton Y hY with ⟨v, _, rfl⟩
      rw [memBit_one_shiftLeft] at huY; simp at huY; subst huY; exact hY
    · intro hX
      rcases hAt_singleton X hX with ⟨u, _, rfl⟩
      refine ⟨u, mem_maskElems.mpr ?_, rfl⟩
      exact subsetMask_iff.mp (subset_unionAll hX) u (by simp [memBit_one_shiftLeft])
  have hA1_sum : ((icAtoms A).map maskCard).sum = a := by
    have hmap : (icAtoms A).map maskCard = (icAtoms A).map (fun _ => 1) := List.map_congr_left hAt_card1
    have hones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := fun L => by
      induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [hmap]; exact hones (icAtoms A)
  let Rna := sdiffMask R W
  let Wna := (maskElems R).filter (fun w => !memBit w W)
  have hWna_nd : Wna.Nodup := (maskElems_nodup R).filter _
  have hWna_len : Wna.length = maskCard R - a := by
    have hsp := length_filter_add_not (maskElems R) (fun w => memBit w W)
    have h1_len : ((maskElems R).filter (fun w => memBit w W)).length = a := by
      rw [← hW_card]; unfold maskCard
      apply nodup_length_eq_of_iff ((maskElems_nodup R).filter _) (maskElems_nodup W)
      intro u; rw [List.mem_filter, mem_maskElems, mem_maskElems]
      exact ⟨fun h => h.2, fun hu => ⟨subsetMask_iff.mp hWR u hu, hu⟩⟩
    dsimp [Wna, maskCard] at *; omega
  have hcbar_na_r2 : ∀ w ∈ Wna, cbar w ∈ icRank2 A := by
    intro w hw
    have hw' := List.mem_filter.mp hw
    have hwR : memBit w R = true := mem_maskElems.mp hw'.1
    have hwW : memBit w W = false := by simpa using hw'.2
    have hcm := hcbar_mem w hwR
    have hch := hcbar_hit w hwR
    have hc0 : cbar w ≠ 0 := fun h => by rw [h, memBit_zero] at hch; cases hch
    refine mem_icRank2_iff.mpr ⟨hcm, hc0, fun hAt => ?_⟩
    have hcw := subsetMask_iff.mp (subset_unionAll hAt) w hch
    rw [hwW] at hcw; cases hcw
  have hba_lb : maskCard R - a ≤ b := by
    have hle := card_le_of_injOn (A := Wna) (B := icRank2 A) cbar hWna_nd hcbar_na_r2
      (fun w1 h1 w2 h2 => hcbar_inj w1 w2
        (mem_maskElems.mp (List.mem_filter.mp h1).1) (mem_maskElems.mp (List.mem_filter.mp h2).1))
    omega
  have hRna_split : ∀ B ∈ icRank2 A,
      maskCard (B &&& Rna) = (Wna.filter (fun w => memBit w B)).length := by
    intro B hB
    unfold maskCard
    apply nodup_length_eq_of_iff (maskElems_nodup _) (hWna_nd.filter _)
    intro w
    rw [mem_maskElems, memBit_and, Bool.and_eq_true, List.mem_filter, List.mem_filter, mem_maskElems]
    dsimp [Rna]; rw [memBit_sdiffMask, Bool.and_eq_true]
    exact ⟨fun ⟨hwB, hwR, hnw⟩ => ⟨⟨hwR, by simpa using hnw⟩, hwB⟩,
      fun ⟨⟨hwR, hnw⟩, hwB⟩ => ⟨hwB, hwR, by simpa using hnw⟩⟩
  have hWna_filter_len : ∀ w ∈ Wna, ((icRank2 A).filter (fun B => memBit w B)).length = 1 := by
    intro w hw
    have hw' := List.mem_filter.mp hw
    have hwR : memBit w R = true := mem_maskElems.mp hw'.1
    have hcw_r2 := hcbar_na_r2 w hw
    have hcw_hit := hcbar_hit w hwR
    have hmem_cw : cbar w ∈ (icRank2 A).filter (fun B => memBit w B) :=
      List.mem_filter.mpr ⟨hcw_r2, hcw_hit⟩
    have hun_cw : ∀ B ∈ (icRank2 A).filter (fun B => memBit w B), B = cbar w := fun B hB => by
      have hB' := List.mem_filter.mp hB
      have hsub_cw := hcbar_min w B hwR (mem_icRank2_iff.mp hB'.1).1 hB'.2
      exact Classical.byContradiction fun hne =>
        ic_rank2_not_strictSubset h0 hH3 hcw_r2 hB'.1 (strictSubsetMask_iff.mpr ⟨Ne.symm hne, hsub_cw⟩)
    cases hf : (icRank2 A).filter (fun B => memBit w B) with
    | nil => rw [hf] at hmem_cw; cases hmem_cw
    | cons B1 t =>
      have hB1 : B1 = cbar w := hun_cw B1 (by rw [hf]; simp)
      cases t with
      | nil => simp
      | cons B2 _ =>
        exfalso
        have hB2 : B2 = B1 := (hun_cw B2 (by rw [hf]; simp)).trans hB1.symm
        exact (List.nodup_cons.mp (hf ▸ hA2_nd.filter _)).1 (by simp [hB2])
  have hsum_Rna : ((icRank2 A).map (fun B => maskCard (B &&& Rna))).sum = maskCard R - a := by
    have h1 : ((icRank2 A).map (fun B => maskCard (B &&& Rna))).sum =
        ((icRank2 A).map (fun B => (Wna.filter (fun w => memBit w B)).length)).sum := by
      congr 1; exact List.map_congr_left hRna_split
    have hdc := double_count_bool (icRank2 A) Wna (fun B w => memBit w B)
    have hcast_eq : ∀ (L : List Nat), Int.ofNat L.sum = (L.map Int.ofNat).sum := fun L => by
      induction L with | nil => simp | cons x xs ih => simp only [List.sum_cons, List.map_cons, int_ofNat_add, ih]
    have hdc_nat : ((icRank2 A).map (fun B => (Wna.filter (fun w => memBit w B)).length)).sum =
        (Wna.map (fun w => ((icRank2 A).filter (fun B => memBit w B)).length)).sum := by
      have h1' : Int.ofNat ((icRank2 A).map (fun B => (Wna.filter (fun w => memBit w B)).length)).sum =
          Int.ofNat (Wna.map (fun w => ((icRank2 A).filter (fun B => memBit w B)).length)).sum := by
        rw [hcast_eq, hcast_eq]; simp only [List.map_map]; exact hdc
      exact Int.ofNat.inj h1'
    have hWna_map : (Wna.map (fun w => ((icRank2 A).filter (fun B => memBit w B)).length)).sum = Wna.length := by
      have hm := List.map_congr_left hWna_filter_len
      have hones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := fun L => by
        induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
      rw [hm]; exact hones Wna
    rw [hWna_map, hWna_len] at hdc_nat
    rw [h1, hdc_nat]
  let S_nat := ((icRank2 A).map (fun B => maskCard (B &&& W))).sum
  have hsplit_B : ∀ B ∈ icRank2 A, maskCard B = maskCard (B &&& W) + maskCard (B &&& Rna) := by
    intro B hB
    have hBR := hsub B (mem_icRank2_iff.mp hB).1
    have hdisj : ((B &&& W) &&& (B &&& Rna)) = 0 := by
      apply mask_ext.mp; intro z; simp only [memBit_and, memBit_zero, Rna, memBit_sdiffMask]
      cases memBit z B <;> cases memBit z W <;> cases memBit z R <;> rfl
    have hun : ((B &&& W) ||| (B &&& Rna)) = B := by
      apply mask_ext.mp; intro z; simp only [memBit_or, memBit_and, Rna, memBit_sdiffMask]
      cases hzB : memBit z B with
      | false => simp
      | true =>
        have hzR := subsetMask_iff.mp hBR z hzB
        cases memBit z W <;> simp [hzR]
    have hcard_eq : maskCard B = maskCard ((B &&& W) ||| (B &&& Rna)) := congrArg maskCard hun.symm
    rw [hcard_eq]
    exact maskCard_or_disjoint hdisj
  have hA2_sum : barSum (icRank2 A) = S_nat + (maskCard R - a) := by
    unfold barSum
    have h1 : (icRank2 A).map maskCard = (icRank2 A).map (fun B => maskCard (B &&& W) + maskCard (B &&& Rna)) :=
      List.map_congr_left hsplit_B
    have hadd : ∀ L : List Nat, (L.map (fun B => maskCard (B &&& W) + maskCard (B &&& Rna))).sum =
        (L.map (fun B => maskCard (B &&& W))).sum + (L.map (fun B => maskCard (B &&& Rna))).sum := by
      intro L; induction L with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
    rw [h1, hadd, hsum_Rna]
  have hbar_eq : barSum A = maskCard R + S_nat := by
    unfold barSum at hA2_sum
    rw [hpart_sum, hA1_sum, hA2_sum]; omega
  have hS_eq : S = S_nat := by dsimp [S]; rw [hbar_eq]; omega
  let P_W := pairsOf (maskElems W)
  have hPW_nd : P_W.Nodup := pairsOf_nodup (maskElems_nodup W)
  have hPW_len : 2 * P_W.length = a * (a - 1) := by
    dsimp [P_W]; rw [length_pairsOf, ← hW_card]; rfl
  let predW : Nat → (Nat × Nat) → Bool := fun B p => memBit p.1 B && memBit p.2 B
  have hPB_len : ∀ B : Nat, 2 * (P_W.filter (predW B)).length =
      maskCard (B &&& W) * (maskCard (B &&& W) - 1) := by
    intro B
    dsimp [P_W, predW]
    rw [pairsOf_filter (maskElems W) (fun u => memBit u B)]
    rw [length_pairsOf]
    have hlen_eq : ((maskElems W).filter (fun u => memBit u B)).length = maskCard (B &&& W) := by
      unfold maskCard
      apply nodup_length_eq_of_iff ((maskElems_nodup W).filter _) (maskElems_nodup _)
      intro u; rw [List.mem_filter, mem_maskElems, mem_maskElems, memBit_and, Bool.and_eq_true]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [hlen_eq]
  have hPB_disj : ∀ B1 ∈ icRank2 A, ∀ B2 ∈ icRank2 A, B1 ≠ B2 → ∀ p ∈ P_W,
      predW B1 p = true → predW B2 p = true → False := by
    intro B1 h1 B2 h2 hne p hp hp1 hp2
    have hp' := mem_pairsOf_ne (maskElems_nodup W) hp
    simp only [predW, Bool.and_eq_true] at hp1 hp2
    have h12 : memBit p.1 (B1 &&& B2) = true ∧ memBit p.2 (B1 &&& B2) = true := by
      rw [memBit_and, memBit_and, hp1.1, hp2.1, hp1.2, hp2.2]; exact ⟨rfl, rfl⟩
    have hcard_ge2 : maskCard (B1 &&& B2) ≥ 2 := by
      have hsub2 : subsetMask ((1 <<< p.1) ||| (1 <<< p.2)) (B1 &&& B2) = true := by
        rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
        exact ⟨fun z hz => by rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact h12.1,
               fun z hz => by rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact h12.2⟩
      have hle := maskCard_le_of_subset hsub2
      have hd0 : ((1 <<< p.1) &&& (1 <<< p.2)) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
        by_cases hzp : z = p.1 <;> simp [hzp, hp'.2.2]
      rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hle
      exact hle
    rcases ic_rank2_inter_in_zero_or_atoms h0 hic hH3 h1 h2 hne with h0' | hAt
    · rw [h0', maskCard_zero] at hcard_ge2; omega
    · rw [hAt_card1 _ hAt] at hcard_ge2; omega
  have hsum_PB : ((icRank2 A).map (fun B => (P_W.filter (predW B)).length)).sum ≤ P_W.length :=
    sum_disjoint_filter_le (icRank2 A) P_W hPW_nd predW hPB_disj hA2_nd
  have hr2_card_ge2 : ∀ B ∈ icRank2 A, maskCard B ≥ 2 := by
    intro B hB
    have hB' := mem_icRank2_iff.mp hB
    exact Classical.byContradiction fun hlt => by
      have hc0 := maskCard_pos_iff.mpr hB'.2.1
      have hc1 : maskCard B = 1 := by omega
      apply hB'.2.2
      refine mem_icAtoms_iff.mpr ⟨hB'.1, hB'.2.1, fun E hEA hE0 hEB => ?_⟩
      exact Classical.byContradiction fun hne => by
        have hltE := maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hne, hEB⟩)
        have hE1 := maskCard_pos_iff.mpr hE0
        omega
  have hb_ub : b ≤ a * (a - 1) / 2 + (maskCard R - a) := by
    have hsp := length_filter_add_not (icRank2 A) (fun B => (B &&& Rna) == 0)
    have h1_le : ((icRank2 A).filter (fun B => (B &&& Rna) == 0)).length ≤ a * (a - 1) / 2 := by
      let pure := (icRank2 A).filter (fun B => (B &&& Rna) == 0)
      have hpure_le : pure.length ≤ (pure.map (fun B => (P_W.filter (predW B)).length)).sum := by
        have hpure_ge1 : ∀ B ∈ pure, (P_W.filter (predW B)).length ≥ 1 := by
          intro B hB
          have hB' := List.mem_filter.mp hB
          have hB_eq : B &&& W = B := by
            have hspB := hsplit_B B hB'.1
            have h0' : (B &&& Rna) = 0 := beq_iff_eq.mp hB'.2
            rw [h0', maskCard_zero, Nat.add_zero] at hspB
            exact Classical.byContradiction fun hne => by
              have hlt := maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hne, subsetMask_and_left B W⟩)
              omega
          have h2 := hr2_card_ge2 B hB'.1
          have hp2 := hPB_len B
          rw [hB_eq] at hp2
          have hmul2 : maskCard B * (maskCard B - 1) ≥ 2 :=
            Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
          omega
        have hsum_ge_len : ∀ ls : List Nat, (∀ B ∈ ls, (P_W.filter (predW B)).length ≥ 1) →
            ls.length ≤ (ls.map (fun B => (P_W.filter (predW B)).length)).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons x xs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hx := hls x (by simp)
            have hxs := ih (fun y hy => hls y (by simp [hy]))
            omega
        exact hsum_ge_len pure hpure_ge1
      have hsub_sum : (pure.map (fun B => (P_W.filter (predW B)).length)).sum ≤
          ((icRank2 A).map (fun B => (P_W.filter (predW B)).length)).sum := by
        have hf := sum_filter_add_not (icRank2 A) (fun B => (B &&& Rna) == 0) (fun B => (P_W.filter (predW B)).length)
        dsimp [pure]; omega
      have hPW_div : P_W.length = a * (a - 1) / 2 := by
        rw [← hPW_len, Nat.mul_comm 2 P_W.length, Nat.mul_div_cancel _ (by decide)]
      dsimp only [pure] at hpure_le hsub_sum
      omega
    have h2_le : ((icRank2 A).filter (fun B => !((B &&& Rna) == 0))).length ≤ maskCard R - a := by
      let nonpure := (icRank2 A).filter (fun B => !((B &&& Rna) == 0))
      have hnp_ge1 : ∀ B ∈ nonpure, maskCard (B &&& Rna) ≥ 1 := fun B hB =>
        maskCard_pos_iff.mpr (by simpa [nonpure] using (List.mem_filter.mp hB).2)
      have hnp_le : nonpure.length ≤ (nonpure.map (fun B => maskCard (B &&& Rna))).sum := by
        have hsum_ge_len : ∀ ls : List Nat, (∀ B ∈ ls, maskCard (B &&& Rna) ≥ 1) →
            ls.length ≤ (ls.map (fun B => maskCard (B &&& Rna))).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons x xs ih =>
            have hx := hls x (by simp)
            have hxs := ih (fun y hy => hls y (by simp [hy]))
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact hsum_ge_len nonpure hnp_ge1
      have hsub_sum : (nonpure.map (fun B => maskCard (B &&& Rna))).sum ≤
          ((icRank2 A).map (fun B => maskCard (B &&& Rna))).sum := by
        have hf := sum_filter_add_not (icRank2 A) (fun B => (B &&& Rna) == 0) (fun B => maskCard (B &&& Rna))
        dsimp [nonpure]
        have hf2 : (((icRank2 A).filter (fun B => !((B &&& Rna) == 0))).map (fun B => maskCard (B &&& Rna))).sum ≤
            ((icRank2 A).map (fun B => maskCard (B &&& Rna))).sum := by omega
        exact hf2
      dsimp only [nonpure] at hnp_le hsub_sum
      omega
    dsimp [b]; omega
  have hb0_S : b = 0 → S = 0 := by
    intro hb0
    have he : icRank2 A = [] := List.eq_nil_of_length_eq_zero hb0
    have hS0 : S_nat = 0 := by dsimp [S_nat]; rw [he]; simp
    omega
  have hS_ab : S ≤ a * b := by
    have hle_a : ∀ B ∈ icRank2 A, maskCard (B &&& W) ≤ a := fun B _ => by
      rw [← hW_card]; exact maskCard_le_of_subset (subsetMask_and_right B W)
    have hsum_ab : S_nat ≤ (icRank2 A).length * a := by
      dsimp [S_nat]
      have hgen : ∀ ls : List Nat, (∀ B ∈ ls, maskCard (B &&& W) ≤ a) →
          (ls.map (fun B => maskCard (B &&& W))).sum ≤ ls.length * a := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons B Bs ih =>
          have hB := hls B (by simp)
          have hBs := ih (fun x hx => hls x (by simp [hx]))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      exact hgen (icRank2 A) hle_a
    rw [hS_eq]; dsimp [b]; rw [Nat.mul_comm]; exact hsum_ab
  have hquad : (2 * Int.ofNat S - Int.ofNat b) * (2 * Int.ofNat S - Int.ofNat b) ≤
      Int.ofNat (b * b + 4 * a * (a - 1) * b) := by
    let ks : List Int := (icRank2 A).map (fun B => Int.ofNat (maskCard (B &&& W)))
    have hcs := cauchy_schwarz_list_int ks
    have hks_len : ks.length = b := by simp [ks, b]
    have hks_sum : ks.sum = Int.ofNat S := by
      have h1 : ks.sum = Int.ofNat S_nat := by
        dsimp [ks, S_nat]
        induction (icRank2 A) with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      rw [h1, hS_eq]
    have hsq_id : (ks.map (fun x => x * x)).sum =
        Int.ofNat S + Int.ofNat ((icRank2 A).map (fun B => maskCard (B &&& W) * (maskCard (B &&& W) - 1))).sum := by
      rw [hS_eq]
      dsimp [ks, S_nat]
      clear hcs hks_len hks_sum
      induction (icRank2 A) with
      | nil => simp
      | cons B Bs ih =>
        simp only [List.map_cons, List.sum_cons]
        have heq : (↑(maskCard (B &&& W)) : Int) * ↑(maskCard (B &&& W)) =
            ↑(maskCard (B &&& W)) + ↑(maskCard (B &&& W) * (maskCard (B &&& W) - 1)) := by
          cases maskCard (B &&& W) with
          | zero => simp
          | succ k =>
            simp only [Nat.succ_sub_one]
            rw [← natCast_mul_int, ← natCast_add_int]
            congr 1; grind
        rw [heq, ih]
        omega
    have h2_sum : ((icRank2 A).map (fun B => maskCard (B &&& W) * (maskCard (B &&& W) - 1))).sum ≤ a * (a - 1) := by
      have hm1 : ((icRank2 A).map (fun B => maskCard (B &&& W) * (maskCard (B &&& W) - 1))).sum =
          ((icRank2 A).map (fun B => 2 * (P_W.filter (predW B)).length)).sum := by
        congr 1; apply List.map_congr_left; intro B _; exact (hPB_len B).symm
      have hm2 : ∀ L : List Nat, (L.map (fun B => 2 * (P_W.filter (predW B)).length)).sum =
          2 * (L.map (fun B => (P_W.filter (predW B)).length)).sum := fun L => by
        induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
      rw [hm1, hm2]; omega
    rw [hks_len, hks_sum, hsq_id] at hcs
    have h2_int : Int.ofNat ((icRank2 A).map (fun B => maskCard (B &&& W) * (maskCard (B &&& W) - 1))).sum ≤
        Int.ofNat (a * (a - 1)) := Int.ofNat_le.mpr h2_sum
    have hb_nn : 0 ≤ Int.ofNat b := by simp only [Int.ofNat_eq_natCast]; omega
    have hmul_b : Int.ofNat b * (Int.ofNat S + Int.ofNat ((icRank2 A).map (fun B => maskCard (B &&& W) * (maskCard (B &&& W) - 1))).sum) ≤
        Int.ofNat b * (Int.ofNat S + Int.ofNat (a * (a - 1))) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hb_nn
    have hcast_rhs : Int.ofNat (b * b + 4 * a * (a - 1) * b) =
        Int.ofNat b * Int.ofNat b + 4 * Int.ofNat (a * (a - 1)) * Int.ofNat b := by
      rw [int_ofNat_add, int_ofNat_mul, show 4 * a * (a - 1) * b = 4 * ((a * (a - 1)) * b) from by grind]
      rw [int_ofNat_mul 4 ((a * (a - 1)) * b), int_ofNat_mul (a * (a - 1)) b]
      have h4 : Int.ofNat 4 = 4 := rfl
      rw [h4]; grind
    rw [hcast_rhs]
    have hid : (2 * Int.ofNat S - Int.ofNat b) * (2 * Int.ofNat S - Int.ofNat b) =
        4 * (Int.ofNat S * Int.ofNat S - Int.ofNat b * Int.ofNat S) + Int.ofNat b * Int.ofNat b := by grind
    grind
  have hsigma : Int.ofNat (barSum A) ≤ sigmaTopFiberUb (maskCard R) A.length := by
    unfold sigmaTopFiberUb
    have hnot : (A.length ≤ maskCard R || maskCard R == 0) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      exact ⟨by omega, by omega⟩
    rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ha0_lt : a - 1 < maskCard R := by omega
    have hle := (le_natFoldMax (fun a0 =>
      let a' := a0 + 1
      let b' := A.length - 1 - a'
      if b' + a' < maskCard R then 0
      else if b' == 0 then Int.ofNat (maskCard R)
      else
        let disc := b' * b' + 4 * a' * (a' - 1) * b'
        let sk := Nat.min (a' * b') ((b' + kernelSqrt4 disc) / 2)
        Int.ofNat (maskCard R + sk)) (maskCard R) 0).2 (a - 1) ha0_lt
    dsimp only at hle
    have ha_eq : a - 1 + 1 = a := by omega
    have hb_eq : A.length - 1 - a = b := by omega
    rw [ha_eq, hb_eq] at hle
    have hnot_lt : ¬ (b + a < maskCard R) := by omega
    simp only [hnot_lt, ↓reduceIte] at hle
    by_cases hb0 : b = 0
    · have hs0 := hb0_S hb0
      have hb0_b : (b == 0) = true := beq_iff_eq.mpr hb0
      rw [hb0_b] at hle; simp only [↓reduceIte] at hle
      have hbar_r : barSum A = maskCard R := by omega
      rwa [hbar_r]
    · have hb0_b : (b == 0) = false := by simp [beq_eq_false_iff_ne, hb0]
      rw [hb0_b] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle
      let disc := b * b + 4 * a * (a - 1) * b
      let sq := kernelSqrt4 disc
      have hlt_sq : disc < (sq + 1) * (sq + 1) := lt_succ_kernelSqrt4 disc
      have h2s : 2 * Int.ofNat S ≤ Int.ofNat (b + sq) := by
        by_cases hbad : 2 * Int.ofNat S ≥ Int.ofNat (b + sq + 1)
        · exfalso
          have hadd1 : Int.ofNat (b + sq + 1) = Int.ofNat b + Int.ofNat (sq + 1) := by
            rw [Nat.add_assoc, int_ofNat_add]
          rw [hadd1] at hbad
          have hpos : 2 * Int.ofNat S - Int.ofNat b ≥ Int.ofNat (sq + 1) := by omega
          have hsq_nn : 0 ≤ Int.ofNat (sq + 1) := by simp only [Int.ofNat_eq_natCast]; omega
          have hpos_nn : 0 ≤ 2 * Int.ofNat S - Int.ofNat b := by omega
          have hmul := Int.mul_le_mul hpos hpos hsq_nn hpos_nn
          have hlt_int : Int.ofNat disc < Int.ofNat (sq + 1) * Int.ofNat (sq + 1) := by
            rw [← int_ofNat_mul]; exact Int.ofNat_lt.mpr hlt_sq
          dsimp only [disc] at hlt_int
          omega
        · rw [int_ofNat_add (b + sq) 1] at hbad
          have h1 : Int.ofNat 1 = 1 := rfl
          rw [h1] at hbad
          omega
      have h2s_nat : 2 * S ≤ b + sq := by
        have h2s' : Int.ofNat (2 * S) ≤ Int.ofNat (b + sq) := by
          rw [int_ofNat_mul]; exact h2s
        exact Int.ofNat_le.mp h2s'
      have hdiv : S ≤ (b + sq) / 2 := by
        have hdm := Nat.div_add_mod (b + sq) 2
        have hmod : (b + sq) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hS_le_sk : S ≤ Nat.min (a * b) ((b + sq) / 2) := Nat.le_min.mpr ⟨hS_ab, hdiv⟩
      have hbar_le : barSum A ≤ maskCard R + Nat.min (a * b) ((b + sq) / 2) := by omega
      exact Int.le_trans (Int.ofNat_le.mpr hbar_le) hle
  exact ⟨ha1, har, hpart_len, hba_lb, hb_ub, hS_eq.symm ▸ hbar_eq, hb0_S, hS_ab, hquad, hsigma⟩

end FranklHeight5
