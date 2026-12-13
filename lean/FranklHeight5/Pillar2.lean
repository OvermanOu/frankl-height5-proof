import FranklHeight5.Basic

/- Pillar 2: Complete Extinction of |K| >= 5 All-Pairs Full-Top Families (ALL n >= 5, ALL t).
   Zero-WLOG formalization of:
   - Proposition 4.1 (|K| >= 6, all 7 exhaustive cases: r'=0, z0>=2, any wt-1>=2, |M| in {0,1,2,3})
   - Theorem 4.2 (|K| = 5, Cases 2.A, 2.B for any coordinate i<5, 30-pair sandwich, & quartic) -/

namespace FranklHeight5

/-! ## General finite-sum helpers -/

theorem listSum_map_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map f).sum + (L.map g).sum = (L.map (fun x => f x + g x)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem listSum_map_smul {α : Type} (c : Int) (L : List α) (f : α → Int) :
    c * (L.map f).sum = (L.map (fun x => c * f x)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

theorem listSum_filter_eq (L : List Nat) (p : Nat → Bool) (f : Nat → Int) :
    ((L.filter p).map f).sum = (L.map (fun x => if p x then f x else 0)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons]
    cases p a <;> simp [List.sum_cons, ih]

theorem listSum_map_congr {α : Type} {L : List α} {f g : α → Int} (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_map_le {α : Type} {L : List α} {f g : α → Int} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_map_nonneg {α : Type} {L : List α} {f : α → Int} (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem listSum_map_eq_zero_of_nonneg {α : Type} {L : List α} {f : α → Int}
    (hnn : ∀ x ∈ L, 0 ≤ f x) (hsum : (L.map f).sum = 0) : ∀ x ∈ L, f x = 0 := by
  induction L with
  | nil => intro _ hx; simp at hx
  | cons a t ih =>
    intro x hx
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha := hnn a (by simp)
    have htnn : ∀ y ∈ t, 0 ≤ f y := fun y hy => hnn y (List.mem_cons_of_mem a hy)
    have hts := listSum_map_nonneg htnn
    have ha0 : f a = 0 := by omega
    have hts0 : (t.map f).sum = 0 := by omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha0
    · exact ih htnn hts0 x hxt

theorem listSum_map_one {α : Type} (L : List α) :
    (L.map (fun _ => (1 : Int))).sum = (L.length : Int) := by
  induction L with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem listSum_map_zero {α : Type} (L : List α) :
    (L.map (fun _ => (0 : Int))).sum = 0 := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_comp_eq_aux {α : Type} (pairs : List α) (L : List Nat) (fn : α → Nat)
    (zf : Nat → Int) (hmem : ∀ p ∈ pairs, fn p ∈ L) (hnd : L.Nodup) :
    (pairs.map (fun p => zf (fn p))).sum =
      (L.map (fun m => ((pairs.filter (fun p => fn p == m)).length : Int) * zf m)).sum := by
  induction pairs with
  | nil =>
    have hcon : (L.map (fun m => (([].filter (fun p => fn p == m)).length : Int) * zf m)).sum =
        (L.map (fun _ => (0 : Int))).sum := by
      apply listSum_map_congr; intro _ _; simp
    rw [hcon, listSum_map_zero]
    simp
  | cons a t ih =>
    have haL : fn a ∈ L := hmem a (by simp)
    have ih' := ih (fun p hp => hmem p (List.mem_cons_of_mem a hp))
    simp only [List.map_cons, List.sum_cons, ih']
    have hstep :
        zf (fn a) + (L.map (fun m => ((t.filter (fun p => fn p == m)).length : Int) * zf m)).sum =
        (L.map (fun m => (((a :: t).filter (fun p => fn p == m)).length : Int) * zf m)).sum := by
      have hsub :
          (L.map (fun m => if fn a == m then zf m else (0 : Int))).sum = zf (fn a) := by
        clear hmem t ih ih'
        revert hnd haL
        induction L with
        | nil => intro _ haL; simp at haL
        | cons x xs ihl =>
          intro hnd haL
          have hxnd := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp haL with heq | hmemx
          · have hbeq : (fn a == x) = true := beq_iff_eq.mpr heq
            have hzero : (xs.map (fun m => if fn a == m then zf m else (0 : Int))).sum = 0 := by
              have hzero' : (xs.map (fun m => if fn a == m then zf m else (0 : Int))).sum =
                  (xs.map (fun _ => (0 : Int))).sum := by
                apply listSum_map_congr
                intro y hy
                have hne : fn a ≠ y := fun h => hxnd.1 (heq ▸ h ▸ hy)
                simp [beq_false_of_ne hne]
              rw [hzero', listSum_map_zero]
            rw [hbeq]
            simp only [↓reduceIte, heq]
            have hzero_x : (xs.map (fun m => if x == m then zf m else (0 : Int))).sum = 0 := by
              simpa [heq] using hzero
            rw [hzero_x]; omega
          · have hne : fn a ≠ x := fun h => hxnd.1 (h ▸ hmemx)
            have hbf : (fn a == x) = false := beq_false_of_ne hne
            have hrec := ihl hxnd.2 hmemx
            rw [hbf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
      rw [← hsub, listSum_map_add]
      apply listSum_map_congr
      intro m _
      simp only [List.filter_cons]
      by_cases hm : fn a == m
      · have heq : fn a = m := beq_iff_eq.mp hm
        simp [hm, List.length_cons]
        grind
      · have hbf : (fn a == m) = false := by simp [hm]
        simp [hbf]
    exact hstep

/-! ## Part 1: |K| >= 6 All-Pairs Full-Top Extinction (Proposition 4.1) -/

def pop6 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0)

def bal6 (zf : Nat → Int) (i : Nat) : Int :=
  ((List.range 64).map (fun m => if m.testBit i then zf m else -zf m)).sum

def sumBal6 (zf : Nat → Int) : Int :=
  bal6 zf 0 + bal6 zf 1 + bal6 zf 2 + bal6 zf 3 + bal6 zf 4 + bal6 zf 5

def w6Masks (wt : Nat) : List Nat :=
  (List.range 64).filter (fun m => pop6 m == wt)

def coeff6 (m : Nat) : Int :=
  (if m.testBit 0 then (1 : Int) else -1) + (if m.testBit 1 then 1 else -1) +
  (if m.testBit 2 then 1 else -1) + (if m.testBit 3 then 1 else -1) +
  (if m.testBit 4 then 1 else -1) + (if m.testBit 5 then 1 else -1)

theorem coeff6_eq_wt_formula :
    (List.range 64).all (fun m =>
      coeff6 m ==
        (if m == 0 then (-6 : Int) else 0) +
        (if pop6 m == 1 then -4 else 0) +
        (if pop6 m == 2 then -2 else 0) +
        (if pop6 m == 4 then 2 else 0) +
        (if pop6 m == 5 then 4 else 0) +
        (if m == 63 then 6 else 0)) = true := by
  decide

theorem sumBal6_wt_identity (zf : Nat → Int) :
    sumBal6 zf =
      -6 * zf 0 -
      4 * ((w6Masks 1).map zf).sum -
      2 * ((w6Masks 2).map zf).sum +
      2 * ((w6Masks 4).map zf).sum +
      4 * ((w6Masks 5).map zf).sum +
      6 * zf 63 := by
  unfold sumBal6 bal6
  have hcomb :
      ((List.range 64).map (fun m => if m.testBit 0 then zf m else -zf m)).sum +
      ((List.range 64).map (fun m => if m.testBit 1 then zf m else -zf m)).sum +
      ((List.range 64).map (fun m => if m.testBit 2 then zf m else -zf m)).sum +
      ((List.range 64).map (fun m => if m.testBit 3 then zf m else -zf m)).sum +
      ((List.range 64).map (fun m => if m.testBit 4 then zf m else -zf m)).sum +
      ((List.range 64).map (fun m => if m.testBit 5 then zf m else -zf m)).sum =
      ((List.range 64).map (fun m => coeff6 m * zf m)).sum := by
    repeat rw [listSum_map_add]
    apply listSum_map_congr
    intro m _
    unfold coeff6
    cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;>
      cases m.testBit 3 <;> cases m.testBit 4 <;> cases m.testBit 5 <;> grind
  rw [hcomb]
  have hwt := coeff6_eq_wt_formula
  simp only [List.all_eq_true, beq_iff_eq] at hwt
  have hz0 : ((List.range 64).map (fun m => if m == 0 then zf m else 0)).sum = zf 0 := by
    have hsplit := listSum_filter_eq (List.range 64) (fun m => m == 0) zf
    have hfil : (List.range 64).filter (fun m => m == 0) = [0] := by decide
    rw [← hsplit, hfil]; simp
  have hz63 : ((List.range 64).map (fun m => if m == 63 then zf m else 0)).sum = zf 63 := by
    have hsplit := listSum_filter_eq (List.range 64) (fun m => m == 63) zf
    have hfil : (List.range 64).filter (fun m => m == 63) = [63] := by decide
    rw [← hsplit, hfil]; simp
  have hrhs :
      (-6 : Int) * zf 0 + (-4) * ((w6Masks 1).map zf).sum + (-2) * ((w6Masks 2).map zf).sum +
      2 * ((w6Masks 4).map zf).sum + 4 * ((w6Masks 5).map zf).sum + 6 * zf 63 =
      ((List.range 64).map (fun m => coeff6 m * zf m)).sum := by
    rw [← hz0, ← hz63]
    unfold w6Masks
    repeat rw [listSum_filter_eq]
    repeat rw [listSum_map_smul]
    repeat rw [listSum_map_add]
    apply listSum_map_congr
    intro m hm
    have hm' := hwt m hm
    rw [hm']
    cases h0 : m == 0 <;> cases h1 : pop6 m == 1 <;> cases h2 : pop6 m == 2 <;>
      cases h4 : pop6 m == 4 <;> cases h5 : pop6 m == 5 <;> cases h63 : m == 63 <;>
      simp <;> grind
  omega

theorem k6_w1_decomp_check :
    (w6Masks 2).all (fun e1 =>
      ((w6Masks 1).map (fun w => if (w &&& e1) != 0 then (1 : Int) else 0)).sum == 2 &&
      ((w6Masks 2).map (fun e => if e == e1 then (1 : Int) else 0)).sum == 1 &&
      ((w6Masks 2).map (fun e => if e != e1 && ((e &&& e1) == 0) then (1 : Int) else 0)).sum == 6) = true := by
  decide

theorem k6_w2_decomp_check :
    (w6Masks 2).all (fun e1 =>
      ((w6Masks 2).filter (fun e2 => (e1 &&& e2) == 0)).all (fun e2 =>
        ((w6Masks 1).all (fun w => ((w &&& e1) == 0) || ((w &&& e2) == 0))) &&
        ((w6Masks 2).map (fun e => if e == e1 || e == e2 then (1 : Int) else 0)).sum == 2 &&
        ((w6Masks 2).map (fun e => if ((e1 ||| e2) &&& e) == 0 then (1 : Int) else 0)).sum == 1 &&
        (w6Masks 2).all (fun e =>
          e == e1 || e == e2 || (((e1 ||| e2) &&& e) == 0) || ((e &&& e1) != 0) || ((e &&& e2) != 0)))) = true := by
  decide

theorem k6_w3_decomp_check :
    (w6Masks 2).all (fun e1 =>
      ((w6Masks 2).filter (fun e2 => (e1 &&& e2) == 0)).all (fun e2 =>
        ((w6Masks 2).filter (fun e3 => ((e1 ||| e2) &&& e3) == 0)).all (fun e3 =>
          (((w6Masks 2).map (fun e => if e == e1 || e == e2 || e == e3 then (1 : Int) else 0)).sum == 3) &&
          (w6Masks 2).all (fun e =>
            e == e1 || e == e2 || e == e3 || ((e &&& e1) != 0) || ((e &&& e2) != 0) || ((e &&& e3) != 0))))) = true := by
  decide

/-- Proposition 4.1 (|K| >= 6 Full-Top Extinction across ALL r' >= 0, zero-WLOG). -/
theorem prop_pillar2_k_ge_6_extinction
    (rp : Int) (zf : Nat → Int)
    (hrp : rp ≥ 0)
    (hbal : ∀ i, i < 6 → bal6 zf i = 0)
    (_hnn : ∀ m, m < 64 → zf m ≥ 0)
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
      ∀ q, q ∈ w6Masks 2 → q ≠ e → (q &&& e) ≠ 0 → zf q = 0) : False := by
  have hs0 : sumBal6 zf = 0 := by
    unfold sumBal6
    rw [hbal 0 (by decide), hbal 1 (by decide), hbal 2 (by decide),
        hbal 3 (by decide), hbal 4 (by decide), hbal 5 (by decide)]
    decide
  rw [sumBal6_wt_identity] at hs0
  have hw4_lb : ((w6Masks 4).map zf).sum ≥ 15 := by
    have hconst : ((w6Masks 4).map (fun _ => (1 : Int))).sum = 15 := by decide
    rw [← hconst]
    apply listSum_map_le
    intro m hm
    have hm' : m < 64 ∧ pop6 m = 4 := by
      unfold w6Masks at hm; simpa using List.mem_filter.mp hm
    exact hw45 m hm'.1 (Or.inl hm'.2)
  have hw5_lb : ((w6Masks 5).map zf).sum ≥ 6 := by
    have hconst : ((w6Masks 5).map (fun _ => (1 : Int))).sum = 6 := by decide
    rw [← hconst]
    apply listSum_map_le
    intro m hm
    have hm' : m < 64 ∧ pop6 m = 5 := by
      unfold w6Masks at hm; simpa using List.mem_filter.mp hm
    exact hw45 m hm'.1 (Or.inr hm'.2)
  by_cases hr0 : rp = 0
  · -- Case 0: r' = 0
    have hz0 := hz0_r0 hr0
    have hw1_ub : ((w6Masks 1).map zf).sum ≤ 6 := by
      have hconst : ((w6Masks 1).map (fun _ => (1 : Int))).sum = 6 := by decide
      rw [← hconst]
      apply listSum_map_le
      intro m hm
      have hm' : m < 64 ∧ pop6 m = 1 := by unfold w6Masks at hm; simpa using List.mem_filter.mp hm
      have := hw12_ub m hm'.1 (Or.inl hm'.2); omega
    have hw2_ub : ((w6Masks 2).map zf).sum ≤ 15 := by
      have hconst : ((w6Masks 2).map (fun _ => (1 : Int))).sum = 15 := by decide
      rw [← hconst]
      apply listSum_map_le
      intro m hm
      have hm' : m < 64 ∧ pop6 m = 2 := by unfold w6Masks at hm; simpa using List.mem_filter.mp hm
      have := hw12_ub m hm'.1 (Or.inr hm'.2); omega
    omega
  · -- r' >= 1
    have hr1 : rp ≥ 1 := by omega
    by_cases hz0_ge2 : zf 0 ≥ 2
    · -- Case 1: zf 0 >= 2
      have hw1_zero : ((w6Masks 1).map zf).sum = 0 := by
        rw [← listSum_map_zero (w6Masks 1)]; apply listSum_map_congr
        intro m hm
        have hm' : m < 64 ∧ pop6 m = 1 := by unfold w6Masks at hm; simpa using List.mem_filter.mp hm
        exact h6_z0 hz0_ge2 m hm'.1 (Or.inl hm'.2)
      have hw2_zero : ((w6Masks 2).map zf).sum = 0 := by
        rw [← listSum_map_zero (w6Masks 2)]; apply listSum_map_congr
        intro m hm
        have hm' : m < 64 ∧ pop6 m = 2 := by unfold w6Masks at hm; simpa using List.mem_filter.mp hm
        exact h6_z0 hz0_ge2 m hm'.1 (Or.inr hm'.2)
      omega
    · have hz0_le1 : zf 0 ≤ 1 := by omega
      by_cases hw1_heavy : ∃ i ∈ List.range 6, zf (1 <<< i) ≥ 2
      · -- Case 2: some i < 6 has zf (1 <<< i) >= 2
        obtain ⟨i, hi_mem, hi_ge2⟩ := hw1_heavy
        have hi : i < 6 := List.mem_range.mp hi_mem
        obtain ⟨hother, hw2_all0⟩ := h6_w1 i hi hi_ge2
        have hw1_ub : ((w6Masks 1).map zf).sum ≤ rp + 1 := by
          have hcon : ((w6Masks 1).map zf).sum =
              ((w6Masks 1).map (fun w => if w == (1 <<< i) then zf w else 0)).sum := by
            apply listSum_map_congr; intro w hw
            by_cases hwi : w = 1 <<< i
            · simp [hwi]
            · simp only [beq_false_of_ne hwi, Bool.false_eq_true, ↓reduceIte]
              have hfind : ∀ w ∈ w6Masks 1, ∃ j < 6, w = 1 <<< j := by decide
              obtain ⟨j, hj, rfl⟩ := hfind w hw
              exact hother j hj (fun hji => hwi (by rw [hji]))
          rw [hcon]
          have hsum_single : ((w6Masks 1).map (fun w => if w == (1 <<< i) then rp + 1 else 0)).sum = rp + 1 := by
            have hall : ∀ i ∈ List.range 6,
                ((w6Masks 1).map (fun w => if w == (1 <<< i) then (1 : Int) else 0)).sum = 1 := by decide
            have h1 := hall i hi_mem
            have hsm := listSum_map_smul (rp + 1) (w6Masks 1) (fun w => if w == (1 <<< i) then (1 : Int) else 0)
            have hcon2 : ((w6Masks 1).map (fun w => (rp + 1) * (if w == (1 <<< i) then (1 : Int) else 0))).sum =
                ((w6Masks 1).map (fun w => if w == (1 <<< i) then rp + 1 else 0)).sum := by
              apply listSum_map_congr; intro w _; by_cases h : w == (1 <<< i) <;> simp [h]
            rw [← hcon2, ← hsm, h1]; omega
          rw [← hsum_single]; apply listSum_map_le; intro w hw
          by_cases hwi : w == (1 <<< i)
          · simp only [hwi, ↓reduceIte]
            have hm' : w < 64 ∧ pop6 w = 1 := by unfold w6Masks at hw; simpa using List.mem_filter.mp hw
            exact hw12_ub w hm'.1 (Or.inl hm'.2)
          · simp [hwi]
        have hw2_zero : ((w6Masks 2).map zf).sum = 0 := by
          rw [← listSum_map_zero (w6Masks 2)]; apply listSum_map_congr
          intro m hm
          have hm' : m < 64 ∧ pop6 m = 2 := by unfold w6Masks at hm; simpa using List.mem_filter.mp hm
          exact hw2_all0 m hm'.1 hm'.2
        omega
      · -- Cases 3..6: all wt-1 <= 1
        have hw1_all_le1 : ∀ w ∈ w6Masks 1, zf w ≤ 1 := by
          intro w hw
          have hfind : ∀ w ∈ w6Masks 1, ∃ j ∈ List.range 6, w = 1 <<< j := by decide
          obtain ⟨j, hj, rfl⟩ := hfind w hw
          by_cases hle : zf (1 <<< j) ≤ 1
          · exact hle
          · exfalso; exact hw1_heavy ⟨j, hj, by omega⟩
        by_cases he1_ex : ∃ e1 ∈ w6Masks 2, zf e1 ≥ 2
        · obtain ⟨e1, he1_mem, he1_ge2⟩ := he1_ex
          by_cases he2_ex : ∃ e2 ∈ w6Masks 2, (e1 &&& e2) == 0 ∧ zf e2 ≥ 2
          · obtain ⟨e2, he2_mem, he12_disj, he2_ge2⟩ := he2_ex
            have hm2 := k6_w2_decomp_check
            simp only [List.all_eq_true, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm2
            have hm2_e12 := hm2 e1 he1_mem e2 ⟨he2_mem, by simpa using he12_disj⟩
            have hw1_zero : ((w6Masks 1).map zf).sum = 0 := by
              rw [← listSum_map_zero (w6Masks 1)]; apply listSum_map_congr
              intro w hw
              rcases hm2_e12.1.1.1 w hw with h01 | h02
              · exact h6_w2_w1 e1 he1_mem he1_ge2 w hw h01
              · exact h6_w2_w1 e2 he2_mem he2_ge2 w hw h02
            by_cases he3_ex : ∃ e3 ∈ w6Masks 2, ((e1 ||| e2) &&& e3) == 0 ∧ zf e3 ≥ 2
            · -- Case 6: |M| = 3
              obtain ⟨e3, he3_mem, he123_disj, he3_ge2⟩ := he3_ex
              have hm3 := k6_w3_decomp_check
              simp only [List.all_eq_true, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm3
              have hm3_e := hm3 e1 he1_mem e2 ⟨he2_mem, by simpa using he12_disj⟩ e3 ⟨he3_mem, by simpa using he123_disj⟩
              have hw2_ub : ((w6Masks 2).map zf).sum ≤ 3 * (rp + 1) := by
                have hub_e : ∀ e ∈ w6Masks 2, zf e ≤ (if e == e1 || e == e2 || e == e3 then rp + 1 else 0) := by
                  intro e he
                  have hm_e : e < 64 ∧ pop6 e = 2 := by unfold w6Masks at he; simpa using List.mem_filter.mp he
                  by_cases hs : e = e1 ∨ e = e2 ∨ e = e3
                  · rcases hs with rfl | rfl | rfl <;> simp [hw12_ub e hm_e.1 (Or.inr hm_e.2)]
                  · have hne1 : e ≠ e1 := fun h => hs (Or.inl h)
                    have hne2 : e ≠ e2 := fun h => hs (Or.inr (Or.inl h))
                    have hne3 : e ≠ e3 := fun h => hs (Or.inr (Or.inr h))
                    simp [beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3]
                    rcases hm3_e.2 e he with ((((rfl | rfl) | rfl) | h1) | h2) | h3
                    · exact False.elim (hne1 rfl)
                    · exact False.elim (hne2 rfl)
                    · exact False.elim (hne3 rfl)
                    · have h := h6_w2_w2 e1 he1_mem he1_ge2 e he hne1 (by simpa using h1); omega
                    · have h := h6_w2_w2 e2 he2_mem he2_ge2 e he hne2 (by simpa using h2); omega
                    · have h := h6_w2_w2 e3 he3_mem he3_ge2 e he hne3 (by simpa using h3); omega
                have hsm := listSum_map_smul (rp + 1) (w6Masks 2) (fun e => if e == e1 || e == e2 || e == e3 then (1 : Int) else 0)
                have hcon : ((w6Masks 2).map (fun e => (rp + 1) * (if e == e1 || e == e2 || e == e3 then (1 : Int) else 0))).sum =
                    ((w6Masks 2).map (fun e => if e == e1 || e == e2 || e == e3 then rp + 1 else 0)).sum := by
                  apply listSum_map_congr; intro e _; by_cases h : (e == e1 || e == e2 || e == e3) <;> simp [h]
                have hcard3 : ((w6Masks 2).map (fun e => if e == e1 || e == e2 || e == e3 then (1 : Int) else 0)).sum = 3 := by
                  have hraw := k6_w3_decomp_check
                  simp only [List.all_eq_true, List.mem_filter, Bool.and_eq_true] at hraw
                  have hc := (hraw e1 he1_mem e2 ⟨he2_mem, he12_disj⟩ e3 ⟨he3_mem, he123_disj⟩).1
                  simpa [beq_iff_eq] using hc
                have hle := listSum_map_le hub_e
                have h3eq : ((w6Masks 2).map (fun e => if e == e1 || e == e2 || e == e3 then rp + 1 else 0)).sum = 3 * (rp + 1) := by
                  rw [← hcon, ← hsm, hcard3]
                  omega
                omega
              omega
            · -- Case 5: |M| = 2
              have hw2_ub : ((w6Masks 2).map zf).sum ≤ 2 * (rp + 1) + 1 := by
                have hub_e : ∀ e ∈ w6Masks 2, zf e ≤
                    (if e == e1 || e == e2 then rp + 1 else 0) +
                    (if ((e1 ||| e2) &&& e) == 0 then 1 else 0) := by
                  intro e he
                  have hm_e : e < 64 ∧ pop6 e = 2 := by unfold w6Masks at he; simpa using List.mem_filter.mp he
                  by_cases hs : e = e1 ∨ e = e2
                  · have hnn1 : 0 ≤ (if ((e1 ||| e2) &&& e) == 0 then (1 : Int) else 0) := by split <;> omega
                    rcases hs with rfl | rfl
                    · simp; have := hw12_ub e hm_e.1 (Or.inr hm_e.2); omega
                    · simp; have := hw12_ub e hm_e.1 (Or.inr hm_e.2); omega
                  · have hne1 : e ≠ e1 := fun h => hs (Or.inl h)
                    have hne2 : e ≠ e2 := fun h => hs (Or.inr h)
                    by_cases hdis : ((e1 ||| e2) &&& e) == 0
                    · have hle1 : zf e ≤ 1 := by
                        by_cases h : zf e ≤ 1
                        · exact h
                        · exfalso; exact he3_ex ⟨e, he, hdis, by omega⟩
                      simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hdis]; omega
                    · have hdis0 : ((e1 ||| e2) &&& e) ≠ 0 := by simpa using hdis
                      rcases hm2_e12.2 e he with (((rfl | rfl) | h0) | h1) | h2
                      · exact False.elim (hne1 rfl)
                      · exact False.elim (hne2 rfl)
                      · exact False.elim (hdis0 h0)
                      · have hz := h6_w2_w2 e1 he1_mem he1_ge2 e he hne1 (by simpa using h1)
                        simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hdis, hz]
                      · have hz := h6_w2_w2 e2 he2_mem he2_ge2 e he hne2 (by simpa using h2)
                        simp [beq_false_of_ne hne1, beq_false_of_ne hne2, hdis, hz]
                have hA : ((w6Masks 2).map (fun e => if e == e1 || e == e2 then rp + 1 else 0)).sum = 2 * (rp + 1) := by
                  have hsm := listSum_map_smul (rp + 1) (w6Masks 2) (fun e => if e == e1 || e == e2 then (1 : Int) else 0)
                  have hcon : ((w6Masks 2).map (fun e => (rp + 1) * (if e == e1 || e == e2 then (1 : Int) else 0))).sum =
                      ((w6Masks 2).map (fun e => if e == e1 || e == e2 then rp + 1 else 0)).sum := by
                    apply listSum_map_congr; intro e _; by_cases h : (e == e1 || e == e2) <;> simp [h]
                  rw [← hcon, ← hsm]
                  have hm2_sum : ((w6Masks 2).map (fun e => if e == e1 || e == e2 then (1 : Int) else 0)).sum = 2 := by
                    simpa [Bool.or_eq_true, beq_iff_eq] using hm2_e12.1.1.2
                  rw [hm2_sum]; omega
                have hB : ((w6Masks 2).map (fun e => if ((e1 ||| e2) &&& e) == 0 then (1 : Int) else 0)).sum = 1 := by
                  simpa [beq_iff_eq] using hm2_e12.1.2
                have hsum := listSum_map_add (w6Masks 2)
                  (fun e => if e == e1 || e == e2 then rp + 1 else 0)
                  (fun e => if ((e1 ||| e2) &&& e) == 0 then (1 : Int) else 0)
                have hle := listSum_map_le hub_e
                omega
              omega
          · -- Case 4: |M| = 1
            have hm1 := k6_w1_decomp_check
            simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hm1
            have hm1_e := hm1 e1 he1_mem
            have hw1_ub : ((w6Masks 1).map zf).sum ≤ 2 := by
              have hub_w : ∀ w ∈ w6Masks 1, zf w ≤ (if (w &&& e1) != 0 then (1 : Int) else 0) := by
                intro w hw
                by_cases h0 : (w &&& e1) = 0
                · have hz := h6_w2_w1 e1 he1_mem he1_ge2 w hw h0
                  simp [h0, hz]
                · have hne0 : ((w &&& e1) != 0) = true := bne_iff_ne.mpr h0
                  simp only [hne0, ↓reduceIte]
                  exact hw1_all_le1 w hw
              have hle := listSum_map_le hub_w
              rw [hm1_e.1.1] at hle
              exact hle
            have hw2_ub : ((w6Masks 2).map zf).sum ≤ rp + 7 := by
              have hub_e : ∀ e ∈ w6Masks 2, zf e ≤
                  (if e == e1 then rp + 1 else 0) +
                  (if e != e1 && ((e &&& e1) == 0) then 1 else 0) := by
                intro e he
                have hm_e : e < 64 ∧ pop6 e = 2 := by unfold w6Masks at he; simpa using List.mem_filter.mp he
                by_cases heq : e = e1
                · subst heq; simp; have := hw12_ub e hm_e.1 (Or.inr hm_e.2); omega
                · by_cases hdis : (e &&& e1) == 0
                  · have hle1 : zf e ≤ 1 := by
                      by_cases h : zf e ≤ 1
                      · exact h
                      · exfalso; exact he2_ex ⟨e, he, by simpa [Nat.and_comm] using hdis, by omega⟩
                    simp [beq_false_of_ne heq, hdis]; omega
                  · have hz := h6_w2_w2 e1 he1_mem he1_ge2 e he heq (by simpa using hdis)
                    simp [beq_false_of_ne heq, hdis, hz]
              have hA : ((w6Masks 2).map (fun e => if e == e1 then rp + 1 else 0)).sum = rp + 1 := by
                have hsm := listSum_map_smul (rp + 1) (w6Masks 2) (fun e => if e == e1 then (1 : Int) else 0)
                have hcon : ((w6Masks 2).map (fun e => (rp + 1) * (if e == e1 then (1 : Int) else 0))).sum =
                    ((w6Masks 2).map (fun e => if e == e1 then rp + 1 else 0)).sum := by
                  apply listSum_map_congr; intro e _; by_cases h : e == e1 <;> simp [h]
                rw [← hcon, ← hsm]
                have hm1_sum1 : ((w6Masks 2).map (fun e => if e == e1 then (1 : Int) else 0)).sum = 1 := by
                  simpa [beq_iff_eq] using hm1_e.1.2
                rw [hm1_sum1]; omega
              have hsum := listSum_map_add (w6Masks 2)
                (fun e => if e == e1 then rp + 1 else 0)
                (fun e => if e != e1 && ((e &&& e1) == 0) then (1 : Int) else 0)
              have hm1_sum6 : ((w6Masks 2).map (fun e => if e != e1 && ((e &&& e1) == 0) then (1 : Int) else 0)).sum = 6 := by
                simpa [Bool.and_eq_true, beq_iff_eq] using hm1_e.2
              have hle := listSum_map_le hub_e
              rw [hA, hm1_sum6] at hsum
              omega
            omega
        · -- Case 3: |M| = 0 (all wt-2 <= 1)
          have hw1_ub : ((w6Masks 1).map zf).sum ≤ 6 := by
            have hconst : ((w6Masks 1).map (fun _ => (1 : Int))).sum = 6 := by decide
            rw [← hconst]; apply listSum_map_le; exact hw1_all_le1
          have hw2_ub : ((w6Masks 2).map zf).sum ≤ 15 := by
            have hconst : ((w6Masks 2).map (fun _ => (1 : Int))).sum = 15 := by decide
            rw [← hconst]; apply listSum_map_le
            intro e he
            by_cases h : zf e ≤ 1
            · exact h
            · exfalso; exact he1_ex ⟨e, he, by omega⟩
          omega

/-! ## Part 2: |K| = 5 All-Pairs Full-Top Extinction (Theorem 4.2) -/

def pop5 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0)

def bal5 (zf : Nat → Int) (i : Nat) : Int :=
  ((List.range 32).map (fun m => if m.testBit i then zf m else -zf m)).sum

def sumBal5 (zf : Nat → Int) : Int :=
  bal5 zf 0 + bal5 zf 1 + bal5 zf 2 + bal5 zf 3 + bal5 zf 4

def w5Masks (wt : Nat) : List Nat :=
  (List.range 32).filter (fun m => pop5 m == wt)

def coeff5 (m : Nat) : Int :=
  (if m.testBit 0 then (1 : Int) else -1) + (if m.testBit 1 then 1 else -1) +
  (if m.testBit 2 then 1 else -1) + (if m.testBit 3 then 1 else -1) +
  (if m.testBit 4 then 1 else -1)

theorem coeff5_eq_wt_formula :
    (List.range 32).all (fun m =>
      coeff5 m ==
        (if m == 0 then (-5 : Int) else 0) +
        (if pop5 m == 1 then -3 else 0) +
        (if pop5 m == 2 then -1 else 0) +
        (if pop5 m == 3 then 1 else 0) +
        (if pop5 m == 4 then 3 else 0) +
        (if m == 31 then 5 else 0)) = true := by
  decide

theorem sumBal5_wt_identity (zf : Nat → Int) :
    sumBal5 zf =
      -5 * zf 0 -
      3 * ((w5Masks 1).map zf).sum -
      1 * ((w5Masks 2).map zf).sum +
      1 * ((w5Masks 3).map zf).sum +
      3 * ((w5Masks 4).map zf).sum +
      5 * zf 31 := by
  unfold sumBal5 bal5
  have hcomb :
      ((List.range 32).map (fun m => if m.testBit 0 then zf m else -zf m)).sum +
      ((List.range 32).map (fun m => if m.testBit 1 then zf m else -zf m)).sum +
      ((List.range 32).map (fun m => if m.testBit 2 then zf m else -zf m)).sum +
      ((List.range 32).map (fun m => if m.testBit 3 then zf m else -zf m)).sum +
      ((List.range 32).map (fun m => if m.testBit 4 then zf m else -zf m)).sum =
      ((List.range 32).map (fun m => coeff5 m * zf m)).sum := by
    repeat rw [listSum_map_add]
    apply listSum_map_congr
    intro m _
    unfold coeff5
    cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;>
      cases m.testBit 3 <;> cases m.testBit 4 <;> grind
  rw [hcomb]
  have hwt := coeff5_eq_wt_formula
  simp only [List.all_eq_true, beq_iff_eq] at hwt
  have hz0 : ((List.range 32).map (fun m => if m == 0 then zf m else 0)).sum = zf 0 := by
    have hsplit := listSum_filter_eq (List.range 32) (fun m => m == 0) zf
    have hfil : (List.range 32).filter (fun m => m == 0) = [0] := by decide
    rw [← hsplit, hfil]; simp
  have hz31 : ((List.range 32).map (fun m => if m == 31 then zf m else 0)).sum = zf 31 := by
    have hsplit := listSum_filter_eq (List.range 32) (fun m => m == 31) zf
    have hfil : (List.range 32).filter (fun m => m == 31) = [31] := by decide
    rw [← hsplit, hfil]; simp
  have hrhs :
      (-5 : Int) * zf 0 + (-3) * ((w5Masks 1).map zf).sum + (-1) * ((w5Masks 2).map zf).sum +
      1 * ((w5Masks 3).map zf).sum + 3 * ((w5Masks 4).map zf).sum + 5 * zf 31 =
      ((List.range 32).map (fun m => coeff5 m * zf m)).sum := by
    rw [← hz0, ← hz31]
    unfold w5Masks
    repeat rw [listSum_filter_eq]
    repeat rw [listSum_map_smul]
    repeat rw [listSum_map_add]
    apply listSum_map_congr
    intro m hm
    have hm' := hwt m hm
    rw [hm']
    cases h0 : m == 0 <;> cases h1 : pop5 m == 1 <;> cases h2 : pop5 m == 2 <;>
      cases h3 : pop5 m == 3 <;> cases h4 : pop5 m == 4 <;> cases h31 : m == 31 <;>
      simp <;> grind
  omega

def overlapPairs30 : List (Nat × Nat) :=
  (w5Masks 2).foldl (fun acc p =>
    acc ++ ((w5Masks 2).filter (fun q => p < q && pop5 (p &&& q) == 1)).map (fun q => (p, q))) []

theorem overlapPairs30_checks :
    overlapPairs30.length = 30 ∧
    (w5Masks 3).all (fun m =>
      ((overlapPairs30.filter (fun pq => (pq.1 ||| pq.2) == m)).length : Int) == 3) ∧
    (w5Masks 2).all (fun m =>
      ((overlapPairs30.filter (fun pq => pq.1 == m)).length : Int) +
      ((overlapPairs30.filter (fun pq => pq.2 == m)).length : Int) == 6) ∧
    overlapPairs30.all (fun pq => pop5 (pq.1 ||| pq.2) == 3 && pop5 pq.1 == 2 && pop5 pq.2 == 2) ∧
    (w5Masks 3).Nodup ∧ (w5Masks 2).Nodup := by
  decide

theorem k5_sandwich_identity (r : Int) (zf : Nat → Int) :
    6 * sumBal5 zf =
      30 * (1 - zf 0) +
      18 * ((w5Masks 1).map (fun m => 1 - zf m)).sum +
      3 * ((w5Masks 3).map (fun m => zf m - 1)).sum +
      18 * ((w5Masks 4).map (fun m => zf m - 1)).sum +
      30 * (zf 31 - (r + 1)) +
      (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1)).sum := by
  have hov := overlapPairs30_checks
  have hlen30 : (overlapPairs30.map (fun _ => r + 1)).sum = 30 * (r + 1) := by
    have h1 : (overlapPairs30.map (fun _ => (1 : Int))).sum = 30 := by decide
    have hsm := listSum_map_smul (r + 1) overlapPairs30 (fun _ => (1 : Int))
    have hc : (overlapPairs30.map (fun p => (r + 1) * (1 : Int))).sum = (overlapPairs30.map (fun _ => r + 1)).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [← hc, ← hsm, h1]; omega
  have hjoin : (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2))).sum = 3 * ((w5Masks 3).map zf).sum := by
    have hmem : ∀ pq ∈ overlapPairs30, (pq.1 ||| pq.2) ∈ w5Masks 3 := by
      intro pq hpq
      have hprop : overlapPairs30.all (fun pq => pop5 (pq.1 ||| pq.2) == 3) = true := by decide
      have hp := (List.all_eq_true.mp hprop) pq hpq
      unfold w5Masks
      refine List.mem_filter.mpr ⟨?_, hp⟩
      have hlt : ∀ pq ∈ overlapPairs30, (pq.1 ||| pq.2) < 32 := by decide
      exact List.mem_range.mpr (hlt pq hpq)
    rw [sum_map_comp_eq_aux overlapPairs30 (w5Masks 3) (fun pq => pq.1 ||| pq.2) zf hmem hov.2.2.2.2.1]
    rw [listSum_map_smul]
    apply listSum_map_congr
    intro m hm
    have hc3 := (List.all_eq_true.mp hov.2.1) m hm
    simp at hc3
    rw [hc3]
  have hlegs :
      (overlapPairs30.map (fun pq => zf pq.1)).sum + (overlapPairs30.map (fun pq => zf pq.2)).sum =
      6 * ((w5Masks 2).map zf).sum := by
    have hm1 : ∀ pq ∈ overlapPairs30, pq.1 ∈ w5Masks 2 := by
      intro pq hpq
      have hprop : overlapPairs30.all (fun pq => pop5 pq.1 == 2 && (pq.1 < 32)) = true := by decide
      have hp := Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hprop) pq hpq)
      unfold w5Masks; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa using hp.2), hp.1⟩
    have hm2 : ∀ pq ∈ overlapPairs30, pq.2 ∈ w5Masks 2 := by
      intro pq hpq
      have hprop : overlapPairs30.all (fun pq => pop5 pq.2 == 2 && (pq.2 < 32)) = true := by decide
      have hp := Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hprop) pq hpq)
      unfold w5Masks; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa using hp.2), hp.1⟩
    rw [sum_map_comp_eq_aux overlapPairs30 (w5Masks 2) (fun pq => pq.1) zf hm1 hov.2.2.2.2.2]
    rw [sum_map_comp_eq_aux overlapPairs30 (w5Masks 2) (fun pq => pq.2) zf hm2 hov.2.2.2.2.2]
    rw [listSum_map_add, listSum_map_smul]
    apply listSum_map_congr
    intro m hm
    have hc6 := (List.all_eq_true.mp hov.2.2.1) m hm
    simp at hc6
    have : (((overlapPairs30.filter (fun pq => pq.1 == m)).length : Int) * zf m +
        ((overlapPairs30.filter (fun pq => pq.2 == m)).length : Int) * zf m) =
        (((overlapPairs30.filter (fun pq => pq.1 == m)).length : Int) +
        ((overlapPairs30.filter (fun pq => pq.2 == m)).length : Int)) * zf m := by grind
    rw [this, hc6]
  have hov_sum :
      (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1)).sum =
      3 * ((w5Masks 3).map zf).sum - 6 * ((w5Masks 2).map zf).sum + 30 * (r + 1) := by
    have hsplit1 :
        (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1)).sum +
        (overlapPairs30.map (fun pq => zf pq.1)).sum + (overlapPairs30.map (fun pq => zf pq.2)).sum =
        (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2))).sum + (overlapPairs30.map (fun _ => r + 1)).sum := by
      repeat rw [listSum_map_add]
      apply listSum_map_congr; intro pq _; omega
    omega
  have hw1_sum : ((w5Masks 1).map (fun m => 1 - zf m)).sum = 5 - ((w5Masks 1).map zf).sum := by
    have h5 : ((w5Masks 1).map (fun _ => (1 : Int))).sum = 5 := by decide
    have hadd := listSum_map_add (w5Masks 1) (fun m => 1 - zf m) zf
    have hc : ((w5Masks 1).map (fun m => 1 - zf m + zf m)).sum = ((w5Masks 1).map (fun _ => (1 : Int))).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [hc, h5] at hadd; omega
  have hw3_sum : ((w5Masks 3).map (fun m => zf m - 1)).sum = ((w5Masks 3).map zf).sum - 10 := by
    have h10 : ((w5Masks 3).map (fun _ => (1 : Int))).sum = 10 := by decide
    have hadd := listSum_map_add (w5Masks 3) (fun m => zf m - 1) (fun _ => (1 : Int))
    have hc : ((w5Masks 3).map (fun m => zf m - 1 + 1)).sum = ((w5Masks 3).map zf).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [hc, h10] at hadd; omega
  have hw4_sum : ((w5Masks 4).map (fun m => zf m - 1)).sum = ((w5Masks 4).map zf).sum - 5 := by
    have h5 : ((w5Masks 4).map (fun _ => (1 : Int))).sum = 5 := by decide
    have hadd := listSum_map_add (w5Masks 4) (fun m => zf m - 1) (fun _ => (1 : Int))
    have hc : ((w5Masks 4).map (fun m => zf m - 1 + 1)).sum = ((w5Masks 4).map zf).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [hc, h5] at hadd; omega
  rw [sumBal5_wt_identity, hov_sum, hw1_sum, hw3_sum, hw4_sum]
  omega

-- Case 2.B linear combination for ANY coordinate i < 5 (zero WLOG!)
def k5Case2BCoeff (i m : Nat) : Int :=
  let t0 : Int := if 0 == i then 0 else if m.testBit 0 then 7 else -7;
  let t1 : Int := if 1 == i then 0 else if m.testBit 1 then 7 else -7;
  let t2 : Int := if 2 == i then 0 else if m.testBit 2 then 7 else -7;
  let t3 : Int := if 3 == i then 0 else if m.testBit 3 then 7 else -7;
  let t4 : Int := if 4 == i then 0 else if m.testBit 4 then 7 else -7;
  -((if m.testBit i then (4 : Int) else -4) + (t0 + t1 + t2 + t3 + t4))

theorem k5_case2b_coeff_identity :
    (List.range 5).all (fun i =>
      (List.range 32).all (fun m =>
        let pi := 1 <<< i
        let lhs := k5Case2BCoeff i m
        let rhs :=
          (if m == 0 then (32 : Int) else 0) +
          (if pop5 m == 1 && m != pi then (18 : Int) else 0) +
          (if pop5 m == 2 && (m &&& pi) != 0 then (10 : Int) else 0) +
          (if pop5 m == 3 && (m &&& pi) != 0 then (-4 : Int) else 0) +
          (if m == pi then (24 : Int) else 0) +
          (if pop5 m == 2 && (m &&& pi) == 0 then (4 : Int) else 0) +
          (if pop5 m == 3 && (m &&& pi) == 0 then (-10 : Int) else 0) +
          (if pop5 m == 4 && (m &&& pi) != 0 then (-18 : Int) else 0) +
          (if m == (31 ^^^ pi) then (-24 : Int) else 0) +
          (if m == 31 then (-32 : Int) else 0)
        lhs == rhs)) = true := by
  decide

def k5BalLHS (i : Nat) (zf : Nat → Int) : Int :=
  -(4 * bal5 zf i + 7 * ((List.range 5).map (fun j => if j == i then (0 : Int) else bal5 zf j)).sum)

theorem k5_case2b_sum_identity_coeff :
    (List.range 5).all (fun i =>
      (List.range 32).all (fun m =>
        -(4 * (if m.testBit i then (1 : Int) else -1) +
          7 * ((List.range 5).map (fun j => if j == i then (0 : Int) else if m.testBit j then (1 : Int) else -1)).sum) ==
        k5Case2BCoeff i m)) = true := by
  decide

theorem k5_case2b_sum_identity (i : Nat) (hi : i < 5) (r : Int) (zf : Nat → Int) :
    k5BalLHS i zf +
    32 * (1 - zf 0) - 18 * (((w5Masks 1).filter (fun m => m != (1 <<< i))).map zf).sum -
    10 * (((w5Masks 2).filter (fun m => (m &&& (1 <<< i)) != 0)).map zf).sum +
    4 * (((w5Masks 2).filter (fun e => (e &&& (1 <<< i)) == 0)).map (fun e => zf ((1 <<< i) ||| e) - zf (1 <<< i) - zf e + r + 1)).sum +
    10 * (((w5Masks 3).filter (fun m => (m &&& (1 <<< i)) == 0)).map (fun m => zf m - 1)).sum +
    18 * (((w5Masks 4).filter (fun m => (m &&& (1 <<< i)) != 0)).map (fun m => zf m - 1)).sum +
    24 * (zf (31 ^^^ (1 <<< i)) - 1) + 32 * (zf 31 - (r + 1)) = -(8 * r + 112) := by
  let pi := 1 <<< i
  let edgesNoI := (w5Masks 2).filter (fun e => (e &&& pi) == 0)
  let wt1NoI := (w5Masks 1).filter (fun m => m != pi)
  let wt2WithI := (w5Masks 2).filter (fun m => (m &&& pi) != 0)
  let wt3NoI := (w5Masks 3).filter (fun m => (m &&& pi) == 0)
  let wt4WithI := (w5Masks 4).filter (fun m => (m &&& pi) != 0)
  -- Check that edgesNoI has length 6, maps injection onto wt3WithI, etc. via sum_map_comp_eq_aux!
  have hed6 : edgesNoI.length = 6 := by
    have hall : (List.range 5).all (fun ii => ((w5Masks 2).filter (fun e => (e &&& (1 <<< ii)) == 0)).length == 6) = true := by decide
    have := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
    simpa [edgesNoI, pi] using this
  have hed_join :
      (edgesNoI.map (fun e => zf (pi ||| e))).sum =
      ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) != 0 then zf m else 0)).sum := by
    have hnd : (List.range 32).Nodup := by decide
    have hmem : ∀ e ∈ edgesNoI, (pi ||| e) ∈ List.range 32 := by
      have hall : (List.range 5).all (fun ii =>
          ((w5Masks 2).filter (fun e => (e &&& (1 <<< ii)) == 0)).all (fun e => ((1 <<< ii) ||| e) < 32)) = true := by decide
      intro e he
      have := (List.all_eq_true.mp ((List.all_eq_true.mp hall) i (List.mem_range.mpr hi))) e he
      exact List.mem_range.mpr (by simpa [pi] using this)
    rw [sum_map_comp_eq_aux edgesNoI (List.range 32) (fun e => pi ||| e) zf hmem hnd]
    apply listSum_map_congr
    intro m hm
    have hall : (List.range 5).all (fun ii => (List.range 32).all (fun mm =>
        (((w5Masks 2).filter (fun e => (e &&& (1 <<< ii)) == 0)).filter (fun e => ((1 <<< ii) ||| e) == mm)).length ==
        (if pop5 mm == 3 && (mm &&& (1 <<< ii)) != 0 then 1 else 0))) = true := by decide
    have hc := (List.all_eq_true.mp ((List.all_eq_true.mp hall) i (List.mem_range.mpr hi))) m hm
    simp only [beq_iff_eq] at hc
    rw [show (((w5Masks 2).filter (fun e => (e &&& pi) == 0)).filter (fun e => (pi ||| e) == m)).length =
        (if pop5 m == 3 && (m &&& pi) != 0 then 1 else 0) by simpa [pi] using hc]
    cases pop5 m == 3 && (m &&& pi) != 0 <;> simp
  have hed_pi : (edgesNoI.map (fun _ => zf pi)).sum = 6 * zf pi := by
    have hsum6 : (edgesNoI.map (fun _ => (1 : Int))).sum = 6 := by rw [listSum_map_one, hed6]; decide
    have hsm := listSum_map_smul (zf pi) edgesNoI (fun _ => (1 : Int))
    have hc : (edgesNoI.map (fun _ => zf pi * (1 : Int))).sum = (edgesNoI.map (fun _ => zf pi)).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [← hc, ← hsm, hsum6]; omega
  have hed_r1 : (edgesNoI.map (fun _ => r + 1)).sum = 6 * (r + 1) := by
    have hsum6 : (edgesNoI.map (fun _ => (1 : Int))).sum = 6 := by rw [listSum_map_one, hed6]; decide
    have hsm := listSum_map_smul (r + 1) edgesNoI (fun _ => (1 : Int))
    have hc : (edgesNoI.map (fun _ => (r + 1) * (1 : Int))).sum = (edgesNoI.map (fun _ => r + 1)).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [← hc, ← hsm, hsum6]; omega
  have hed_tot :
      (edgesNoI.map (fun e => zf (pi ||| e) - zf pi - zf e + r + 1)).sum =
      ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) != 0 then zf m else 0)).sum -
      6 * zf pi - (edgesNoI.map zf).sum + 6 * (r + 1) := by
    have hsp :
        (edgesNoI.map (fun e => zf (pi ||| e) - zf pi - zf e + r + 1)).sum +
        (edgesNoI.map (fun _ => zf pi)).sum + (edgesNoI.map zf).sum =
        (edgesNoI.map (fun e => zf (pi ||| e))).sum + (edgesNoI.map (fun _ => r + 1)).sum := by
      repeat rw [listSum_map_add]
      apply listSum_map_congr; intro _ _; omega
    omega
  -- Express bal sum over range 32
  have hbal_coeff :
      k5BalLHS i zf =
      ((List.range 32).map (fun m => k5Case2BCoeff i m * zf m)).sum := by
    unfold k5BalLHS bal5
    have h5 : ∀ f : Nat → Int, ((List.range 5).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro f; simp [List.range_succ]; omega
    have hjs : ((List.range 5).map (fun j => if j == i then (0 : Int) else ((List.range 32).map (fun m => if m.testBit j then zf m else -zf m)).sum)).sum =
        ((List.range 32).map (fun m => ((List.range 5).map (fun j => if j == i then (0 : Int) else if m.testBit j then (1 : Int) else -1)).sum * zf m)).sum := by
      rw [h5]
      have hcon : ∀ j ∈ List.range 5,
          (if j == i then (0 : Int) else ((List.range 32).map (fun m => if m.testBit j then zf m else -zf m)).sum) =
          ((List.range 32).map (fun m => (if j == i then (0 : Int) else if m.testBit j then (1 : Int) else -1) * zf m)).sum := by
        intro j _
        by_cases hj : j == i
        · simp [hj, listSum_map_zero]
        · simp [hj]; apply listSum_map_congr; intro m _; cases m.testBit j <;> simp
      rw [hcon 0 (by decide), hcon 1 (by decide), hcon 2 (by decide), hcon 3 (by decide), hcon 4 (by decide)]
      repeat rw [listSum_map_add]
      apply listSum_map_congr; intro m _
      rw [h5]
      grind
    rw [hjs, listSum_map_smul, listSum_map_smul]
    have hsub : ∀ f g : Nat → Int, -((List.range 32 |>.map f).sum + (List.range 32 |>.map g).sum) =
        (List.range 32 |>.map (fun m => -f m - g m)).sum := by
      intro f g
      have h1 := listSum_map_add (List.range 32) f g
      have h2 := listSum_map_add (List.range 32) (fun m => f m + g m) (fun m => -f m - g m)
      have hc : ((List.range 32).map (fun m => f m + g m + (-f m - g m))).sum = 0 := by
        have hcz : ((List.range 32).map (fun m => f m + g m + (-f m - g m))).sum =
            ((List.range 32).map (fun _ => (0 : Int))).sum := by
          apply listSum_map_congr; intro _ _; omega
        rw [hcz, listSum_map_zero]
      rw [hc] at h2; omega
    rw [hsub]
    have hcoeff_id := k5_case2b_sum_identity_coeff
    simp only [List.all_eq_true, beq_iff_eq] at hcoeff_id
    apply listSum_map_congr; intro m hm
    have hidm :
        -(4 * (if m.testBit i then (1 : Int) else -1) +
          7 * ((List.range 5).map (fun j => if j == i then (0 : Int) else if m.testBit j then (1 : Int) else -1)).sum) =
        k5Case2BCoeff i m := by
      simpa [beq_iff_eq] using hcoeff_id i (List.mem_range.mpr hi) m hm
    have hbal_m :
        -(4 * if m.testBit i = true then zf m else -zf m) -
          7 * (((List.range 5).map (fun j => if j == i then (0 : Int) else if m.testBit j then (1 : Int) else -1)).sum * zf m) =
        (-(4 * (if m.testBit i then (1 : Int) else -1) +
          7 * ((List.range 5).map (fun j => if j == i then (0 : Int) else if m.testBit j then (1 : Int) else -1)).sum)) * zf m := by
      cases m.testBit i <;> grind
    rw [hbal_m, hidm]
  have hwt3_4 : wt3NoI.length = 4 := by
    have hall : (List.range 5).all (fun ii => ((w5Masks 3).filter (fun m => (m &&& (1 <<< ii)) == 0)).length == 4) = true := by decide
    have := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
    simpa [wt3NoI, pi] using this
  have hwt4_4 : wt4WithI.length = 4 := by
    have hall : (List.range 5).all (fun ii => ((w5Masks 4).filter (fun m => (m &&& (1 <<< ii)) != 0)).length == 4) = true := by decide
    have := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
    simpa [wt4WithI, pi] using this
  have hwt3_sub : (wt3NoI.map (fun m => zf m - 1)).sum = (wt3NoI.map zf).sum - 4 := by
    have h4 : (wt3NoI.map (fun _ => (1 : Int))).sum = 4 := by rw [listSum_map_one, hwt3_4]; decide
    have had := listSum_map_add wt3NoI (fun m => zf m - 1) (fun _ => (1 : Int))
    have hc : (wt3NoI.map (fun m => zf m - 1 + 1)).sum = (wt3NoI.map zf).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [hc, h4] at had; omega
  have hwt4_sub : (wt4WithI.map (fun m => zf m - 1)).sum = (wt4WithI.map zf).sum - 4 := by
    have h4 : (wt4WithI.map (fun _ => (1 : Int))).sum = 4 := by rw [listSum_map_one, hwt4_4]; decide
    have had := listSum_map_add wt4WithI (fun m => zf m - 1) (fun _ => (1 : Int))
    have hc : (wt4WithI.map (fun m => zf m - 1 + 1)).sum = (wt4WithI.map zf).sum := by
      apply listSum_map_congr; intro _ _; omega
    rw [hc, h4] at had; omega
  have hf1 : (wt1NoI.map zf).sum = ((List.range 32).map (fun m => if pop5 m == 1 && m != pi then zf m else 0)).sum := by
    unfold wt1NoI w5Masks; rw [List.filter_filter, listSum_filter_eq]; apply listSum_map_congr; intro m _
    by_cases h1 : pop5 m == 1 <;> by_cases h2 : m != pi <;> simp [h1, h2]
  have hf2 : (wt2WithI.map zf).sum = ((List.range 32).map (fun m => if pop5 m == 2 && (m &&& pi) != 0 then zf m else 0)).sum := by
    unfold wt2WithI w5Masks; rw [List.filter_filter, listSum_filter_eq]; apply listSum_map_congr; intro m _
    by_cases h1 : pop5 m == 2 <;> by_cases h2 : (m &&& pi) != 0 <;> simp [h1, h2]
  have hfe : (edgesNoI.map zf).sum = ((List.range 32).map (fun m => if pop5 m == 2 && (m &&& pi) == 0 then zf m else 0)).sum := by
    unfold edgesNoI w5Masks; rw [List.filter_filter, listSum_filter_eq]; apply listSum_map_congr; intro m _
    by_cases h1 : pop5 m == 2 <;> by_cases h2 : (m &&& pi) == 0 <;> simp [h1, h2]
  have hf3 : (wt3NoI.map zf).sum = ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) == 0 then zf m else 0)).sum := by
    unfold wt3NoI w5Masks; rw [List.filter_filter, listSum_filter_eq]; apply listSum_map_congr; intro m _
    by_cases h1 : pop5 m == 3 <;> by_cases h2 : (m &&& pi) == 0 <;> simp [h1, h2]
  have hf4 : (wt4WithI.map zf).sum = ((List.range 32).map (fun m => if pop5 m == 4 && (m &&& pi) != 0 then zf m else 0)).sum := by
    unfold wt4WithI w5Masks; rw [List.filter_filter, listSum_filter_eq]; apply listSum_map_congr; intro m _
    by_cases h1 : pop5 m == 4 <;> by_cases h2 : (m &&& pi) != 0 <;> simp [h1, h2]
  have hz0 : ((List.range 32).map (fun m => if m == 0 then zf m else 0)).sum = zf 0 := by
    have hs := listSum_filter_eq (List.range 32) (fun m => m == 0) zf
    have hf : (List.range 32).filter (fun m => m == 0) = [0] := by decide
    rw [← hs, hf]; simp
  have hz31 : ((List.range 32).map (fun m => if m == 31 then zf m else 0)).sum = zf 31 := by
    have hs := listSum_filter_eq (List.range 32) (fun m => m == 31) zf
    have hf : (List.range 32).filter (fun m => m == 31) = [31] := by decide
    rw [← hs, hf]; simp
  have hzpi : ((List.range 32).map (fun m => if m == pi then zf m else 0)).sum = zf pi := by
    have hall : (List.range 5).all (fun ii => (List.range 32).filter (fun m => m == (1 <<< ii)) == [1 <<< ii]) = true := by decide
    have hf := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
    have hs := listSum_filter_eq (List.range 32) (fun m => m == pi) zf
    rw [← hs, (by simpa [pi] using hf : (List.range 32).filter (fun m => m == pi) = [pi])]; simp
  have hzcmp : ((List.range 32).map (fun m => if m == (31 ^^^ pi) then zf m else 0)).sum = zf (31 ^^^ pi) := by
    have hall : (List.range 5).all (fun ii => (List.range 32).filter (fun m => m == (31 ^^^ (1 <<< ii))) == [31 ^^^ (1 <<< ii)]) = true := by decide
    have hf := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
    have hs := listSum_filter_eq (List.range 32) (fun m => m == (31 ^^^ pi)) zf
    rw [← hs, (by simpa [pi] using hf : (List.range 32).filter (fun m => m == (31 ^^^ pi)) = [31 ^^^ pi])]; simp
  have hzero_zf :
      ((List.range 32).map (fun m => k5Case2BCoeff i m * zf m)).sum -
      32 * zf 0 -
      18 * ((List.range 32).map (fun m => if pop5 m == 1 && m != pi then zf m else 0)).sum -
      10 * ((List.range 32).map (fun m => if pop5 m == 2 && (m &&& pi) != 0 then zf m else 0)).sum +
      4 * ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) != 0 then zf m else 0)).sum -
      24 * zf pi -
      4 * ((List.range 32).map (fun m => if pop5 m == 2 && (m &&& pi) == 0 then zf m else 0)).sum +
      10 * ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) == 0 then zf m else 0)).sum +
      18 * ((List.range 32).map (fun m => if pop5 m == 4 && (m &&& pi) != 0 then zf m else 0)).sum +
      24 * zf (31 ^^^ pi) +
      32 * zf 31 = 0 := by
    rw [← hz0, ← hz31, ← hzpi, ← hzcmp]
    have hid := List.all_eq_true.mp (List.all_eq_true.mp k5_case2b_coeff_identity i (List.mem_range.mpr hi))
    have step :
        ((List.range 32).map (fun m => k5Case2BCoeff i m * zf m)).sum =
        32 * ((List.range 32).map (fun m => if m == 0 then zf m else 0)).sum +
        18 * ((List.range 32).map (fun m => if pop5 m == 1 && m != pi then zf m else 0)).sum +
        10 * ((List.range 32).map (fun m => if pop5 m == 2 && (m &&& pi) != 0 then zf m else 0)).sum +
        (-4 : Int) * ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) != 0 then zf m else 0)).sum +
        24 * ((List.range 32).map (fun m => if m == pi then zf m else 0)).sum +
        4 * ((List.range 32).map (fun m => if pop5 m == 2 && (m &&& pi) == 0 then zf m else 0)).sum +
        (-10 : Int) * ((List.range 32).map (fun m => if pop5 m == 3 && (m &&& pi) == 0 then zf m else 0)).sum +
        (-18 : Int) * ((List.range 32).map (fun m => if pop5 m == 4 && (m &&& pi) != 0 then zf m else 0)).sum +
        (-24 : Int) * ((List.range 32).map (fun m => if m == (31 ^^^ pi) then zf m else 0)).sum +
        (-32 : Int) * ((List.range 32).map (fun m => if m == 31 then zf m else 0)).sum := by
      have hite_p : ∀ (P : Prop) [Decidable P] (a x : Int), (if P then a else 0) * x = if P then a * x else 0 := by
        intro P _ a x; by_cases h : P <;> simp [h]
      have hmul_p : ∀ (P : Prop) [Decidable P] (a x : Int), a * (if P then x else 0) = if P then a * x else 0 := by
        intro P _ a x; by_cases h : P <;> simp [h]
      repeat rw [listSum_map_smul]
      repeat rw [listSum_map_add]
      apply listSum_map_congr
      intro m hm
      have hmm := hid m hm
      simp only [beq_iff_eq] at hmm
      rw [hmm]
      simp only [Int.add_mul, hite_p, hmul_p]
      grind (splits := 12)
    omega
  dsimp only [pi, edgesNoI, wt1NoI, wt2WithI, wt3NoI, wt4WithI] at hed_tot hwt3_sub hwt4_sub hf1 hf2 hfe hf3 hf4 hzero_zf
  rw [hbal_coeff, hed_tot, hwt3_sub, hwt4_sub, hf1, hf2, hfe, hf3, hf4]
  omega

/-- Theorem 4.2 (Complete |K| = 5 Full-Top Extinction across ALL r >= 0, zero WLOG). -/
theorem thm_pillar2_k_eq_5_extinction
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
        1 ≤ a ∧ a ≤ r ∧ 0 ≤ b ∧ b ≤ r - a ∧ S * (S - b) ≤ a * (a - 1) * b)) : False := by
  have hs0 : sumBal5 zf = 0 := by
    unfold sumBal5
    rw [hbal 0 (by decide), hbal 1 (by decide), hbal 2 (by decide), hbal 3 (by decide), hbal 4 (by decide)]
    decide
  by_cases hr0 : r = 0
  · -- Case 2.A: r = 0
    have hz0 := hz0_r0 hr0
    rw [sumBal5_wt_identity] at hs0
    have hw1_ub : ((w5Masks 1).map zf).sum ≤ 5 := by
      have h5 : ((w5Masks 1).map (fun _ => (1 : Int))).sum = 5 := by decide
      rw [← h5]; apply listSum_map_le
      intro m hm; have hm' : m < 32 ∧ pop5 m = 1 := by unfold w5Masks at hm; simpa using List.mem_filter.mp hm
      exact hr0_w12 hr0 m hm'.1 (Or.inl hm'.2)
    have hw2_ub : ((w5Masks 2).map zf).sum ≤ 10 := by
      have h10 : ((w5Masks 2).map (fun _ => (1 : Int))).sum = 10 := by decide
      rw [← h10]; apply listSum_map_le
      intro m hm; have hm' : m < 32 ∧ pop5 m = 2 := by unfold w5Masks at hm; simpa using List.mem_filter.mp hm
      exact hr0_w12 hr0 m hm'.1 (Or.inr hm'.2)
    have hw3_lb : ((w5Masks 3).map zf).sum ≥ 10 := by
      have h10 : ((w5Masks 3).map (fun _ => (1 : Int))).sum = 10 := by decide
      rw [← h10]; apply listSum_map_le
      intro m hm; have hm' : m < 32 ∧ pop5 m = 3 := by unfold w5Masks at hm; simpa using List.mem_filter.mp hm
      exact hw34 m hm'.1 (Or.inl hm'.2)
    have hw4_lb : ((w5Masks 4).map zf).sum ≥ 5 := by
      have h5 : ((w5Masks 4).map (fun _ => (1 : Int))).sum = 5 := by decide
      rw [← h5]; apply listSum_map_le
      intro m hm; have hm' : m < 32 ∧ pop5 m = 4 := by unfold w5Masks at hm; simpa using List.mem_filter.mp hm
      exact hw34 m hm'.1 (Or.inr hm'.2)
    omega
  · -- r >= 1
    have hr1 : r ≥ 1 := by omega
    by_cases hw1_heavy : ∃ i ∈ List.range 5, zf (1 <<< i) ≥ 2
    · -- Case 2.B: some i < 5 has zf (1 <<< i) >= 2
      obtain ⟨i, hi_mem, hi_ge2⟩ := hw1_heavy
      have hi : i < 5 := List.mem_range.mp hi_mem
      obtain ⟨hiso, hed⟩ := hn20a_2b i hi hi_ge2
      have hid := k5_case2b_sum_identity i hi r zf
      have hbal_zero : k5BalLHS i zf = 0 := by
        unfold k5BalLHS
        rw [hbal i hi]
        have hsumz : ((List.range 5).map (fun j => if j == i then (0 : Int) else bal5 zf j)).sum = 0 := by
          have hcz : ((List.range 5).map (fun j => if j == i then (0 : Int) else bal5 zf j)).sum =
              ((List.range 5).map (fun _ => (0 : Int))).sum := by
            apply listSum_map_congr; intro j hj
            have hj5 := List.mem_range.mp hj
            by_cases hji : j == i
            · simp [hji]
            · simp [hji, hbal j hj5]
          rw [hcz, listSum_map_zero]
        rw [hsumz]; omega
      have h10 : (((w5Masks 1).filter (fun m => m != (1 <<< i))).map zf).sum = 0 := by
        have hfind : ∀ m ∈ w5Masks 1, ∃ j < 5, m = 1 <<< j := by decide
        have hcz : (((w5Masks 1).filter (fun m => m != (1 <<< i))).map zf).sum =
            (((w5Masks 1).filter (fun m => m != (1 <<< i))).map (fun _ => (0 : Int))).sum := by
          apply listSum_map_congr; intro m hm
          have hm' := List.mem_filter.mp hm
          obtain ⟨j, hj, rfl⟩ := hfind m hm'.1
          have hne : j ≠ i := fun h => by subst h; simp at hm'
          exact (hiso j hj hne).1
        rw [hcz, listSum_map_zero]
      have h20 : (((w5Masks 2).filter (fun m => (m &&& (1 <<< i)) != 0)).map zf).sum = 0 := by
        have hfind : ∀ ii ∈ List.range 5, ∀ m ∈ w5Masks 2, (m &&& (1 <<< ii)) != 0 → ∃ j < 5, j ≠ ii ∧ m = (1 <<< ii) ||| (1 <<< j) := by decide
        have hcz : (((w5Masks 2).filter (fun m => (m &&& (1 <<< i)) != 0)).map zf).sum =
            (((w5Masks 2).filter (fun m => (m &&& (1 <<< i)) != 0)).map (fun _ => (0 : Int))).sum := by
          apply listSum_map_congr; intro m hm
          have hm' := List.mem_filter.mp hm
          obtain ⟨j, hj, hne, rfl⟩ := hfind i hi_mem m hm'.1 hm'.2
          exact (hiso j hj hne).2
        rw [hcz, listSum_map_zero]
      have h_ed_nn : 0 ≤ (((w5Masks 2).filter (fun e => (e &&& (1 <<< i)) == 0)).map (fun e => zf ((1 <<< i) ||| e) - zf (1 <<< i) - zf e + r + 1)).sum :=
        listSum_map_nonneg (fun e he => hed e (List.mem_filter.mp he).1 (by simpa using (List.mem_filter.mp he).2))
      have h_w3_nn : 0 ≤ (((w5Masks 3).filter (fun m => (m &&& (1 <<< i)) == 0)).map (fun m => zf m - 1)).sum := by
        apply listSum_map_nonneg; intro m hm
        have hm' : m < 32 ∧ pop5 m = 3 := by unfold w5Masks at hm; simpa using List.mem_filter.mp (List.mem_filter.mp hm).1
        have := hw34 m hm'.1 (Or.inl hm'.2); omega
      have h_w4_nn : 0 ≤ (((w5Masks 4).filter (fun m => (m &&& (1 <<< i)) != 0)).map (fun m => zf m - 1)).sum := by
        apply listSum_map_nonneg; intro m hm
        have hm' : m < 32 ∧ pop5 m = 4 := by unfold w5Masks at hm; simpa using List.mem_filter.mp (List.mem_filter.mp hm).1
        have := hw34 m hm'.1 (Or.inr hm'.2); omega
      have h_cmp_ge1 : zf (31 ^^^ (1 <<< i)) - 1 ≥ 0 := by
        have hall : (List.range 5).all (fun ii => (31 ^^^ (1 <<< ii)) < 32 && pop5 (31 ^^^ (1 <<< ii)) == 4) = true := by decide
        have hp := Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hall) i hi_mem)
        have := hw34 (31 ^^^ (1 <<< i)) (by simpa using hp.1) (Or.inr (by simpa using hp.2))
        omega
      rw [hbal_zero, h10, h20] at hid
      omega
    · -- Case 2.C: all singletons <= 1 -> 30-pair sandwich forces equality everywhere
      have hw1_le1 : ∀ m ∈ w5Masks 1, zf m ≤ 1 := by
        intro m hm
        have hfind : ∀ m ∈ w5Masks 1, ∃ j ∈ List.range 5, m = 1 <<< j := by decide
        obtain ⟨j, hj, rfl⟩ := hfind m hm
        by_cases h : zf (1 <<< j) ≤ 1
        · exact h
        · exfalso; exact hw1_heavy ⟨j, hj, by omega⟩
      have hsand := k5_sandwich_identity r zf
      rw [hs0] at hsand
      have hw1_nn : 0 ≤ ((w5Masks 1).map (fun m => 1 - zf m)).sum :=
        listSum_map_nonneg (fun m hm => by have := hw1_le1 m hm; omega)
      have hw3_nn : 0 ≤ ((w5Masks 3).map (fun m => zf m - 1)).sum := by
        apply listSum_map_nonneg; intro m hm
        have hm' : m < 32 ∧ pop5 m = 3 := by unfold w5Masks at hm; simpa using List.mem_filter.mp hm
        have := hw34 m hm'.1 (Or.inl hm'.2); omega
      have hw4_nn : 0 ≤ ((w5Masks 4).map (fun m => zf m - 1)).sum := by
        apply listSum_map_nonneg; intro m hm
        have hm' : m < 32 ∧ pop5 m = 4 := by unfold w5Masks at hm; simpa using List.mem_filter.mp hm
        have := hw34 m hm'.1 (Or.inr hm'.2); omega
      have hov_nn : 0 ≤ (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1)).sum :=
        listSum_map_nonneg hn20a_overlap
      have hz0_eq : zf 0 = 1 := by omega
      have hz31_eq : zf 31 = r + 1 := by omega
      have hw1_sum0 : ((w5Masks 1).map (fun m => 1 - zf m)).sum = 0 := by omega
      have hw3_sum0 : ((w5Masks 3).map (fun m => zf m - 1)).sum = 0 := by omega
      have hw4_sum0 : ((w5Masks 4).map (fun m => zf m - 1)).sum = 0 := by omega
      have hov_sum0 : (overlapPairs30.map (fun pq => zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1)).sum = 0 := by omega
      have hw1_eq : ∀ m ∈ w5Masks 1, zf m = 1 := by
        intro m hm
        have h := listSum_map_eq_zero_of_nonneg (fun x hx => by have := hw1_le1 x hx; omega) hw1_sum0 m hm
        omega
      have hw3_eq : ∀ m ∈ w5Masks 3, zf m = 1 := by
        intro m hm
        have h := listSum_map_eq_zero_of_nonneg (fun x hx => by
          have hx' : x < 32 ∧ pop5 x = 3 := by unfold w5Masks at hx; simpa using List.mem_filter.mp hx
          have := hw34 x hx'.1 (Or.inl hx'.2); omega) hw3_sum0 m hm
        omega
      have hw4_eq : ∀ m ∈ w5Masks 4, zf m = 1 := by
        intro m hm
        have h := listSum_map_eq_zero_of_nonneg (fun x hx => by
          have hx' : x < 32 ∧ pop5 x = 4 := by unfold w5Masks at hx; simpa using List.mem_filter.mp hx
          have := hw34 x hx'.1 (Or.inr hx'.2); omega) hw4_sum0 m hm
        omega
      have hov_eq : ∀ pq ∈ overlapPairs30, zf (pq.1 ||| pq.2) - zf pq.1 - zf pq.2 + r + 1 = 0 :=
        listSum_map_eq_zero_of_nonneg hn20a_overlap hov_sum0
      have hw2_eq : ∀ m ∈ w5Masks 2, 2 * zf m = r + 2 := by
        intro e he
        have htriB : (w5Masks 2).all (fun e =>
            (w5Masks 2).any (fun p =>
              (w5Masks 2).any (fun q =>
                (overlapPairs30.elem (e, p) || overlapPairs30.elem (p, e)) &&
                (overlapPairs30.elem (e, q) || overlapPairs30.elem (q, e)) &&
                (overlapPairs30.elem (p, q) || overlapPairs30.elem (q, p)) &&
                (w5Masks 3).elem (e ||| p) && (w5Masks 3).elem (e ||| q) && (w5Masks 3).elem (p ||| q)))) = true := by
          decide
        have hpqB := List.any_eq_true.mp ((List.all_eq_true.mp htriB) e he)
        obtain ⟨p, _, hqB⟩ := hpqB
        obtain ⟨q, _, hcond⟩ := List.any_eq_true.mp hqB
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hcond
        have h1 : zf (e ||| p) - zf e - zf p + r + 1 = 0 := by
          rcases hcond.1.1.1.1.1 with h | h
          · exact hov_eq (e, p) h
          · have hv := hov_eq (p, e) h; dsimp only at hv; rw [Nat.or_comm p e] at hv; omega
        have h2 : zf (e ||| q) - zf e - zf q + r + 1 = 0 := by
          rcases hcond.1.1.1.1.2 with h | h
          · exact hov_eq (e, q) h
          · have hv := hov_eq (q, e) h; dsimp only at hv; rw [Nat.or_comm q e] at hv; omega
        have h3 : zf (p ||| q) - zf p - zf q + r + 1 = 0 := by
          rcases hcond.1.1.1.2 with h | h
          · exact hov_eq (p, q) h
          · have hv := hov_eq (q, p) h; dsimp only at hv; rw [Nat.or_comm q p] at hv; omega
        have hz1 := hw3_eq (e ||| p) hcond.1.1.2
        have hz2 := hw3_eq (e ||| q) hcond.1.2
        have hz3 := hw3_eq (p ||| q) hcond.2
        omega
      have hr2 : r ≥ 2 := by
        have h3m : (3 : Nat) ∈ w5Masks 2 := by decide
        have h3eq := hw2_eq 3 h3m
        omega
      obtain ⟨hS_lb, ha1, har, hb0, hbra, htop_ineq⟩ :=
        h_even_surplus hr1 hz0_eq hz31_eq hw1_eq hw2_eq hw3_eq hw4_eq
      have hSr : S ≥ r := by
        have hsq : (r - 2) * (r - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        have hid : (r * r - 2 * r + 14) - 2 * r = (r - 2) * (r - 2) + 10 := by grind
        omega
      have h27a : 27 * (a * (a - 1) * b) ≤ 4 * (r * r * r) := by
        have ha_nn : a ≥ 0 := by omega
        have p1 : a * (a - 1) ≤ a * a := by
          have : a * a - a * (a - 1) = a := by grind
          omega
        have p2 : a * (a - 1) * b ≤ a * a * b := Int.mul_le_mul_of_nonneg_right p1 hb0
        have p3 : a * a * b ≤ a * a * (r - a) :=
          Int.mul_le_mul_of_nonneg_left hbra (Int.mul_nonneg ha_nn ha_nn)
        have h1 : 27 * (a * (a - 1) * b) ≤ 27 * (a * a * (r - a)) := by omega
        have hcub : 4 * (r * r * r) - 27 * (a * a * (r - a)) = (2 * r - 3 * a) * (2 * r - 3 * a) * (r + 3 * a) := by grind
        have hsq : (2 * r - 3 * a) * (2 * r - 3 * a) ≥ 0 := by
          by_cases hsign : 0 ≤ 2 * r - 3 * a
          · exact Int.mul_nonneg hsign hsign
          · have hns : 0 ≤ -(2 * r - 3 * a) := by omega
            have hrw : (2 * r - 3 * a) * (2 * r - 3 * a) = (-(2 * r - 3 * a)) * (-(2 * r - 3 * a)) := by grind
            rw [hrw]; exact Int.mul_nonneg hns hns
        have hpos : (2 * r - 3 * a) * (2 * r - 3 * a) * (r + 3 * a) ≥ 0 := Int.mul_nonneg hsq (by omega)
        omega
      have hS_prod : 4 * (S * (S - r)) ≥ (r * r - 2 * r + 14) * (r * r - 4 * r + 14) := by
        have h2Sr : 2 * (S - r) ≥ r * r - 4 * r + 14 := by omega
        have hA : (2 * S) * (2 * (S - r)) ≥ (r * r - 2 * r + 14) * (2 * (S - r)) :=
          Int.mul_le_mul_of_nonneg_right hS_lb (by omega)
        have hB : (r * r - 2 * r + 14) * (2 * (S - r)) ≥ (r * r - 2 * r + 14) * (r * r - 4 * r + 14) := by
          have hnn1 : r * r - 2 * r + 14 ≥ 0 := by
            have : r * r - 2 * r + 14 = (r - 1) * (r - 1) + 13 := by grind
            have hsq := Int.mul_nonneg (by omega : r - 1 ≥ 0) (by omega : r - 1 ≥ 0)
            omega
          exact Int.mul_le_mul_of_nonneg_left h2Sr hnn1
        have hrew : 4 * (S * (S - r)) = (2 * S) * (2 * (S - r)) := by grind
        omega
      have hpoly :
          27 * ((r * r - 2 * r + 14) * (r * r - 4 * r + 14)) - 16 * (r * r * r) =
          27 * ((r - 2) * (r - 2) * (r - 2) * (r - 2)) +
          38 * ((r - 2) * (r - 2) * (r - 2)) +
          552 * ((r - 2) * (r - 2)) +
          348 * (r - 2) + 3652 := by grind
      have hu : r - 2 ≥ 0 := by omega
      have hu2 := Int.mul_nonneg hu hu
      have hu3 := Int.mul_nonneg hu2 hu
      have hu4 := Int.mul_nonneg hu3 hu
      have hSb_ge : S * (S - r) ≤ S * (S - b) := by
        have hS0 : S ≥ 0 := by omega
        exact Int.mul_le_mul_of_nonneg_left (by omega : S - r ≤ S - b) hS0
      have hgt : 27 * (4 * (S * (S - r))) > 16 * (r * r * r) := by
        have h1 : 27 * (4 * (S * (S - r))) ≥ 27 * ((r * r - 2 * r + 14) * (r * r - 4 * r + 14)) := by omega
        have h2 : 27 * ((r - 2) * (r - 2) * (r - 2) * (r - 2)) ≥ 0 := Int.mul_nonneg (by omega) hu4
        have h3 : 38 * ((r - 2) * (r - 2) * (r - 2)) ≥ 0 := Int.mul_nonneg (by omega) hu3
        have h4 : 552 * ((r - 2) * (r - 2)) ≥ 0 := Int.mul_nonneg (by omega) hu2
        omega
      have hle : 27 * (4 * (S * (S - r))) ≤ 16 * (r * r * r) := by
        have h1 : S * (S - r) ≤ a * (a - 1) * b := by omega
        have h2 : 27 * (4 * (S * (S - r))) = 4 * (27 * (S * (S - r))) := by grind
        omega
      omega

end FranklHeight5
