import FranklHeight5.Basic

/- Pillar 3: Analytic Extinction of |K| in {3, 4} for ALL r >= 24 (ALL t).
   Formalizes:
   - Lemma 5.1 (N35a: universal r^2/16 surplus law for H<=3 intersection-closed fibers)
   - Theorem 5.4 (N35c: weight-1/3 cancellation at |K|=4, quadratic concavity of c1(r,a),
     polynomial positivity for ALL r >= 30, and kernel-checked exact maxima
     [-16, -33, -52, -73, -96, -121] for r in {24..29}). -/

namespace FranklHeight5

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hrew : x * x = (-x) * (-x) := by grind
    rw [hrew]
    exact Int.mul_nonneg hnx hnx

/-! ## Lemma 5.1 (N35a): Universal r^2 / 16 Surplus Law -/

/-- Case a = 1 (z >= 2, b = z - 2): 16*(r + b*(r - b)) - 8*r*(b + 2) <= r^2. -/
theorem n35a_a1_bound (r b : Int) :
    16 * (r + b * (r - b)) - 8 * r * (b + 2) ≤ r * r := by
  have hid : 16 * (r + b * (r - b)) - 8 * r * (b + 2) = r * r - (4 * b - r) * (4 * b - r) := by grind
  have hsq : (4 * b - r) * (4 * b - r) ≥ 0 := int_sq_nonneg (4 * b - r)
  omega

/-- Case a >= 2: 16*(r + d1*s1 + min(d1, b+1-d1)*(r - s1)) - 8*r*(a + b + 1) <= r^2.
    Note `d1 <= b` holds by definition since `d1 = |{B in A_2 : A_1 subset B}| <= |A_2| = b`. -/
theorem n35a_general_bound (r a b d1 s1 sig : Int)
    (hr : r ≥ 0) (ha : a ≥ 2) (_hb : b ≥ 0)
    (_hd1_nn : d1 ≥ 0) (hd1_ub : d1 ≤ b) (hs1_pos : s1 ≥ 1) (hs1_ub : s1 ≤ r - d1)
    (hsig : sig ≤ r + d1 * s1 + (if d1 ≤ b + 1 - d1 then d1 else b + 1 - d1) * (r - s1)) :
    16 * sig - 8 * r * (a + b + 1) ≤ r * r := by
  by_cases hcase : d1 ≤ b + 1 - d1
  · have hsig' : sig ≤ r + d1 * s1 + d1 * (r - s1) := by simpa [hcase] using hsig
    have hsimp : r + d1 * s1 + d1 * (r - s1) = r + d1 * r := by grind
    have hz : a + b + 1 ≥ 2 * d1 + 2 := by omega
    have hrz : 8 * r * (a + b + 1) ≥ 8 * r * (2 * d1 + 2) := Int.mul_le_mul_of_nonneg_left hz (by omega)
    have hzero : 16 * (r + d1 * r) - 8 * r * (2 * d1 + 2) = 0 := by grind
    have hr2 : 0 ≤ r * r := int_sq_nonneg r
    omega
  · let d2 := b + 1 - d1
    have hd2_ge1 : d2 ≥ 1 := by dsimp [d2]; omega
    have hd2_lt : d2 < d1 := by dsimp [d2]; omega
    have hd2_ub : d2 ≤ r := by omega
    have hsig' : sig ≤ r + d1 * s1 + d2 * (r - s1) := by simpa [hcase, d2] using hsig
    have hz : a + b + 1 ≥ d1 + d2 + 2 := by dsimp [d2]; omega
    have hrz : 8 * r * (a + b + 1) ≥ 8 * r * (d1 + d2 + 2) := Int.mul_le_mul_of_nonneg_left hz (by omega)
    have hdiff : 16 * (r + d1 * s1 + d2 * (r - s1)) - 8 * r * (d1 + d2 + 2) =
        8 * (d1 - d2) * (2 * s1 - r) := by grind
    have hs_le : 2 * s1 - r ≤ r - 2 * d1 := by omega
    have hmul : 8 * (d1 - d2) * (2 * s1 - r) ≤ 8 * (d1 - d2) * (r - 2 * d1) :=
      Int.mul_le_mul_of_nonneg_left hs_le (by omega)
    have hsq_id : 8 * (d1 - d2) * (r - 2 * d1) =
        (r - 2 * d2) * (r - 2 * d2) - (4 * d1 - r - 2 * d2) * (4 * d1 - r - 2 * d2) := by grind
    have hsq1 := int_sq_nonneg (4 * d1 - r - 2 * d2)
    have hr2_diff : r * r - (r - 2 * d2) * (r - 2 * d2) = 4 * d2 * (r - d2) := by grind
    have hr2_sub : 4 * d2 * (r - d2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega

/-! ## Theorem 5.4 (N35c): Weight-1/3 Zero-Excess Cancellation & Asymptotic Extinction -/

theorem k4_wt1_cauchy_step (k W1 : Int) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hW : W1 ≥ 4) :
    4 * (W1 - k) * (W1 - k) ≥ k * (W1 - 4) * (W1 - 4) := by
  have hid :
      4 * (W1 - k) * (W1 - k) - k * (W1 - 4) * (W1 - 4) =
      (4 - k) * (W1 * W1 - 4 * k) := by grind
  have hW2 : W1 * W1 ≥ 16 := by
    have := Int.mul_le_mul hW hW (by omega) (by omega)
    omega
  have hp : (4 - k) * (W1 * W1 - 4 * k) ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  omega

theorem k4_wt13_zero_excess_cancellation (r d3 d4 e0 : Int)
    (hr : r ≥ 0) (hd4 : d4 ≥ 0) (he0 : e0 ≥ 0) :
    let W1 := 2 * r + 4 + d3 + 2 * d4 + 2 * e0
    2 * r * W1 - (W1 - 4) * (W1 - 4) + 2 * r * d3 - 8 * r ≤ 0 := by
  intro W1
  have hid :
      2 * r * W1 - (W1 - 4) * (W1 - 4) + 2 * r * d3 - 8 * r =
      -(4 * r * (d4 + e0) + (d3 + 2 * d4 + 2 * e0) * (d3 + 2 * d4 + 2 * e0)) := by
    dsimp [W1]; grind
  have h1 : 4 * r * (d4 + e0) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h2 := int_sq_nonneg (d3 + 2 * d4 + 2 * e0)
  omega

def p3Poly (r a d : Int) : Int :=
  let b := r - a + d
  let L := r * r - 8 * r + 4 * r * d
  L * (L - 8 * b) - 64 * a * (a - 1) * b

def p3C0 (r a : Int) : Int :=
  (r * r - 8 * r) * (r * r - 16 * r + 8 * a) - 64 * a * (a - 1) * (r - a)

def p3C1 (r a : Int) : Int :=
  8 * r * r * r - 104 * r * r + 32 * a * r + 64 * r - 64 * a * (a - 1)

theorem p3Poly_decomp (r a d : Int) :
    p3Poly r a d = p3C0 r a + p3C1 r a * d + 16 * r * (r - 2) * d * d := by
  unfold p3Poly p3C0 p3C1
  grind

theorem p3Poly_neg_of_surplus (r a d S : Int)
    (hr : r ≥ 13) (ha1 : a ≥ 1) (_har : a ≤ r) (hd : d ≥ 0)
    (htot : 3 * r * r + 4 * r - 16 + (8 * (r + S) - 4 * r * (1 + a + (r - a + d))) ≥ 0)
    (hquad : (2 * S - (r - a + d)) * (2 * S - (r - a + d)) ≤
        (r - a + d) * (r - a + d) + 4 * a * (a - 1) * (r - a + d)) :
    p3Poly r a d < 0 := by
  let b := r - a + d
  let L := r * r - 8 * r + 4 * r * d
  have hS_lb : 8 * S ≥ L + 16 := by
    dsimp [L]
    have hrew : 3 * r * r + 4 * r - 16 + (8 * (r + S) - 4 * r * (1 + a + (r - a + d))) =
        8 * S - (r * r - 8 * r + 4 * r * d + 16) := by grind
    omega
  have hLb_pos : L - 4 * b ≥ 17 := by
    have hrew : L - 4 * b = 4 * a + 4 * d * (r - 1) + r * (r - 12) := by
      dsimp [L, b]; grind
    have h1 : 4 * d * (r - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h2 : r * (r - 12) ≥ 13 := by
      have := Int.mul_le_mul (by omega : r ≥ 13) (by omega : r - 12 ≥ 1) (by omega) (by omega)
      omega
    omega
  have hlt : L - 4 * b < 4 * (2 * S - b) := by
    have : 4 * (2 * S - b) = 8 * S - 4 * b := by grind
    omega
  have hsq_lt : (L - 4 * b) * (L - 4 * b) < (4 * (2 * S - b)) * (4 * (2 * S - b)) := by
    have hdiff : (4 * (2 * S - b)) * (4 * (2 * S - b)) - (L - 4 * b) * (L - 4 * b) =
        (4 * (2 * S - b) - (L - 4 * b)) * (4 * (2 * S - b) + (L - 4 * b)) := by grind
    have hmul : (4 * (2 * S - b) - (L - 4 * b)) * (4 * (2 * S - b) + (L - 4 * b)) ≥ 1 := by
      have := Int.mul_le_mul (by omega : 4 * (2 * S - b) - (L - 4 * b) ≥ 1)
        (by omega : 4 * (2 * S - b) + (L - 4 * b) ≥ 1) (by omega) (by omega)
      omega
    omega
  have h16 : (4 * (2 * S - b)) * (4 * (2 * S - b)) ≤ 16 * (b * b + 4 * a * (a - 1) * b) := by
    have heq : (4 * (2 * S - b)) * (4 * (2 * S - b)) = 16 * ((2 * S - b) * (2 * S - b)) := by grind
    dsimp only [b] at heq ⊢
    omega
  have hpid : (L - 4 * b) * (L - 4 * b) - 16 * (b * b + 4 * a * (a - 1) * b) = p3Poly r a d := by
    unfold p3Poly
    dsimp [L, b]
    grind
  dsimp only [L, b] at *
  omega

theorem p3C1_concavity (r a : Int) :
    (r - 1) * p3C1 r a =
      (r - a) * p3C1 r 1 + (a - 1) * p3C1 r r + 64 * (r - 1) * (a - 1) * (r - a) := by
  unfold p3C1
  grind

theorem p3Poly_pos_ge_30 (r a d : Int) (hr : r ≥ 30) (ha1 : a ≥ 1) (har : a ≤ r) (hd : d ≥ 0) :
    p3Poly r a d > 0 := by
  rw [p3Poly_decomp]
  let u := r - 30
  have hu : u ≥ 0 := by dsimp [u]; omega
  have hu2 := Int.mul_nonneg hu hu
  have hu3 := Int.mul_nonneg hu2 hu
  have hu4 := Int.mul_nonneg hu3 hu
  have hc2_pos : 16 * r * (r - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hc2_d2 : 16 * r * (r - 2) * d * d ≥ 0 := by
    have heq : 16 * r * (r - 2) * d * d = (16 * r * (r - 2)) * (d * d) := by grind
    rw [heq]
    exact Int.mul_nonneg hc2_pos (int_sq_nonneg d)
  have hc1_1 : p3C1 r 1 > 0 := by
    have hid : p3C1 r 1 = 8 * u * u * u + 616 * u * u + 15456 * u + 125280 := by
      unfold p3C1; dsimp [u]; grind
    have p1 : 8 * u * u * u ≥ 0 := by
      have : 8 * u * u * u = 8 * (u * u * u) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) hu3
    have p2 : 616 * u * u ≥ 0 := by
      have : 616 * u * u = 616 * (u * u) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) hu2
    omega
  have hc1_r : p3C1 r r > 0 := by
    have hid : p3C1 r r = 8 * u * u * u + 584 * u * u + 13568 * u + 97440 := by
      unfold p3C1; dsimp [u]; grind
    have p1 : 8 * u * u * u ≥ 0 := by
      have : 8 * u * u * u = 8 * (u * u * u) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) hu3
    have p2 : 584 * u * u ≥ 0 := by
      have : 584 * u * u = 584 * (u * u) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) hu2
    omega
  have hc1_nn : p3C1 r a ≥ 0 := by
    have hcon := p3C1_concavity r a
    have t1 : (r - a) * p3C1 r 1 ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have t2 : (a - 1) * p3C1 r r ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have t3 : 64 * (r - 1) * (a - 1) * (r - a) ≥ 0 := by
      have := Int.mul_nonneg (by omega : 64 * (r - 1) ≥ 0) (Int.mul_nonneg (by omega : a - 1 ≥ 0) (by omega : r - a ≥ 0))
      rw [Int.mul_assoc] at this ⊢
      exact Int.mul_nonneg (by omega : 64 * (r - 1) ≥ 0) (Int.mul_nonneg (by omega : a - 1 ≥ 0) (by omega : r - a ≥ 0))
    have hmul : (r - 1) * p3C1 r a ≥ 0 := by omega
    by_cases hneg : p3C1 r a ≥ 0
    · exact hneg
    · exfalso
      have hbad : (r - 1) * (-p3C1 r a) ≥ 29 := by
        have := Int.mul_le_mul (by omega : r - 1 ≥ 29) (by omega : -p3C1 r a ≥ 1) (by omega) (by omega)
        omega
      have hrew : (r - 1) * (-p3C1 r a) = -((r - 1) * p3C1 r a) := by grind
      omega
  have hc1_d : p3C1 r a * d ≥ 0 := Int.mul_nonneg hc1_nn hd
  have hc0_pos : p3C0 r a > 0 := by
    let L0 := r * r - 8 * r
    have hL0 : L0 ≥ 660 := by
      have hid : L0 = u * u + 52 * u + 660 := by dsimp [L0, u]; grind
      omega
    have hc0_lb : 27 * L0 * (L0 - 8 * r) - 256 * r * r * r > 0 := by
      have hid :
          27 * L0 * (L0 - 8 * r) - 256 * r * r * r =
          27 * u * u * u * u + 2336 * u * u * u + 67896 * u * u + 682560 * u + 572400 := by
        dsimp [L0, u]; grind
      have q1 : 27 * u * u * u * u ≥ 0 := by
        have : 27 * u * u * u * u = 27 * (u * u * u * u) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) hu4
      have q2 : 2336 * u * u * u ≥ 0 := by
        have : 2336 * u * u * u = 2336 * (u * u * u) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) hu3
      have q3 : 67896 * u * u ≥ 0 := by
        have : 67896 * u * u = 67896 * (u * u) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) hu2
      omega
    have hid27 :
        27 * p3C0 r a - (27 * L0 * (L0 - 8 * r) - 256 * r * r * r) =
        216 * a * L0 + 1728 * a * (r - a) + 64 * (2 * r - 3 * a) * (2 * r - 3 * a) * (r + 3 * a) := by
      unfold p3C0; dsimp [L0]; grind
    have t1 : 216 * a * L0 ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have t2 : 1728 * a * (r - a) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have t3 : 64 * (2 * r - 3 * a) * (2 * r - 3 * a) * (r + 3 * a) ≥ 0 := by
      have heq : 64 * (2 * r - 3 * a) * (2 * r - 3 * a) * (r + 3 * a) =
          64 * ((2 * r - 3 * a) * (2 * r - 3 * a)) * (r + 3 * a) := by grind
      rw [heq]
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg (2 * r - 3 * a))) (by omega)
    omega
  omega

/-! ## Exact Kernel Check for 24 <= r <= 29 -/

def sqrtBitLoop : Nat → Nat → Nat → Nat
  | 0, _, res => res
  | k + 1, n, res =>
    let cand := res + (1 <<< k)
    if cand * cand ≤ n then sqrtBitLoop k n cand
    else sqrtBitLoop k n res

def kernelSqrt (n : Nat) : Nat :=
  let s := sqrtBitLoop 12 n 0
  if n < (s + 1) * (s + 1) then s else n

theorem lt_succ_kernelSqrt (n : Nat) : n < (kernelSqrt n + 1) * (kernelSqrt n + 1) := by
  unfold kernelSqrt
  dsimp only
  split
  · assumption
  · have hmul : n ≤ n * n := Nat.le_mul_self n
    have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
    omega

def topSumKBound (a b : Nat) : Nat :=
  if b == 0 then 0
  else Nat.min (a * b) ((b + kernelSqrt (b * b + 4 * a * (a - 1) * b)) / 2)

theorem topSumKBound_sound (a b : Nat) (S : Int)
    (hS_nn : S ≥ 0) (hb0 : b = 0 → S = 0) (hSab : S ≤ ((a * b : Nat) : Int))
    (hquad : (2 * S - (b : Int)) * (2 * S - (b : Int)) ≤
        ((b * b + 4 * a * (a - 1) * b : Nat) : Int)) :
    S ≤ (topSumKBound a b : Int) := by
  by_cases hb : b = 0
  · subst hb
    have := hb0 rfl
    simp [topSumKBound, this]
  · have hb_bne : (b == 0) = false := beq_false_of_ne hb
    have hdef : topSumKBound a b = Nat.min (a * b) ((b + kernelSqrt (b * b + 4 * a * (a - 1) * b)) / 2) := by
      simp [topSumKBound, hb_bne]
    rw [hdef]
    let disc := b * b + 4 * a * (a - 1) * b
    let sq := kernelSqrt disc
    have hlt : disc < (sq + 1) * (sq + 1) := lt_succ_kernelSqrt disc
    have h2s : 2 * S ≤ ((b + sq : Nat) : Int) := by
      by_cases hbad : 2 * S ≥ ((b + sq + 1 : Nat) : Int)
      · exfalso
        have hpos : 2 * S - (b : Int) ≥ ((sq + 1 : Nat) : Int) := by omega
        have hmul : (2 * S - (b : Int)) * (2 * S - (b : Int)) ≥
            ((sq + 1 : Nat) : Int) * ((sq + 1 : Nat) : Int) :=
          Int.mul_le_mul hpos hpos (by omega) (by omega)
        have hlt_int : (disc : Int) < ((sq + 1 : Nat) : Int) * ((sq + 1 : Nat) : Int) := by
          have h1 : (disc : Int) < (((sq + 1) * (sq + 1) : Nat) : Int) := Int.ofNat_lt.mpr hlt
          have h2 : (((sq + 1) * (sq + 1) : Nat) : Int) = ((sq + 1 : Nat) : Int) * ((sq + 1 : Nat) : Int) :=
            Int.natCast_mul (sq + 1) (sq + 1)
          omega
        change (2 * S - (b : Int)) * (2 * S - (b : Int)) ≤ (disc : Int) at hquad
        omega
      · omega
    have hdiv : S ≤ (((b + sq) / 2 : Nat) : Int) := by
      have hdm := congrArg (fun n : Nat => (n : Int)) (Nat.div_add_mod (b + sq) 2)
      have hmod : (b + sq) % 2 < 2 := Nat.mod_lt _ (by decide)
      simp only [Int.natCast_add, Int.natCast_mul] at hdm
      omega
    have hnat : S.toNat ≤ Nat.min (a * b) ((b + sq) / 2) := Nat.le_min.mpr ⟨by omega, by omega⟩
    have hnat_int : (S.toNat : Int) ≤ (Nat.min (a * b) ((b + sq) / 2) : Int) := Int.ofNat_le.mpr hnat
    have hs_eq : (S.toNat : Int) = S := Int.toNat_of_nonneg hS_nn
    rw [hs_eq] at hnat_int
    exact hnat_int

def maxNatRange (f : Nat → Int) : Nat → Nat → Int → Int
  | _, 0, acc => acc
  | lo, k + 1, acc =>
    let v := f (lo + k)
    maxNatRange f lo k (if v > acc then v else acc)

theorem maxNatRange_ge_init (f : Nat → Int) (lo count : Nat) (init : Int) :
    init ≤ maxNatRange f lo count init := by
  induction count generalizing init with
  | zero => simp [maxNatRange]
  | succ k ih =>
    simp only [maxNatRange]
    have hstep : init ≤ (if f (lo + k) > init then f (lo + k) else init) := by split <;> omega
    exact Int.le_trans hstep (ih _)

theorem maxNatRange_mono (f : Nat → Int) (lo count : Nat) {a1 a2 : Int} (h : a1 ≤ a2) :
    maxNatRange f lo count a1 ≤ maxNatRange f lo count a2 := by
  induction count generalizing a1 a2 with
  | zero => exact h
  | succ k ih =>
    simp only [maxNatRange]
    apply ih
    split <;> split <;> omega

theorem maxNatRange_ge_elem (f : Nat → Int) (lo count : Nat) (init : Int)
    {k : Nat} (hk : k < count) :
    f (lo + k) ≤ maxNatRange f lo count init := by
  induction count generalizing init with
  | zero => omega
  | succ m ih =>
    simp only [maxNatRange]
    by_cases heq : k = m
    · subst heq
      have h1 : f (lo + k) ≤ (if f (lo + k) > init then f (lo + k) else init) := by split <;> omega
      exact Int.le_trans h1 (maxNatRange_ge_init f lo k _)
    · exact ih _ (by omega)

def maxStepRange (step : Nat → Int → Int) : Nat → Nat → Int → Int
  | _, 0, acc => acc
  | lo, k + 1, acc => maxStepRange step lo k (step (lo + k) acc)

theorem maxStepRange_ge_init (step : Nat → Int → Int)
    (hinc : ∀ i acc, acc ≤ step i acc) (lo count : Nat) (init : Int) :
    init ≤ maxStepRange step lo count init := by
  induction count generalizing init with
  | zero => simp [maxStepRange]
  | succ k ih =>
    simp only [maxStepRange]
    exact Int.le_trans (hinc (lo + k) init) (ih _)

theorem maxStepRange_ge_elem (step : Nat → Int → Int)
    (hinc : ∀ i acc, acc ≤ step i acc)
    (hmono : ∀ i {a1 a2}, a1 ≤ a2 → step i a1 ≤ step i a2)
    (lo count : Nat) (init : Int) {k : Nat} (hk : k < count) :
    step (lo + k) init ≤ maxStepRange step lo count init := by
  induction count generalizing init with
  | zero => omega
  | succ m ih =>
    simp only [maxStepRange]
    by_cases heq : k = m
    · subst heq
      exact maxStepRange_ge_init step hinc lo k (step (lo + k) init)
    · exact Int.le_trans (hmono (lo + k) (hinc (lo + m) init)) (ih (step (lo + m) init) (by omega))

def rExcessVal (r a b : Nat) : Int :=
  let sk : Int := (topSumKBound a b : Int)
  let ri : Int := (r : Int)
  3 * ri * ri + 4 * ri - 16 + (8 * (ri + sk) - 4 * ri * (1 + (a : Int) + (b : Int)))

def evalRMaxForA (r a : Nat) (acc : Int) : Int :=
  maxNatRange (fun b => rExcessVal r a b) (r - a) ((a * (a - 1)) / 2 + 1) acc

def evalRMaxExcess (r : Nat) : Int :=
  maxStepRange (fun a0 acc => evalRMaxForA r (a0 + 1) acc) 0 r (-(1000000000 : Int))

theorem evalRMaxExcess_le_of_mem (r a b : Nat)
    (ha1 : 1 ≤ a) (har : a ≤ r) (hblo : r - a ≤ b) (hbhi : b ≤ (a * (a - 1)) / 2 + (r - a)) :
    rExcessVal r a b ≤ evalRMaxExcess r := by
  have hk_b : b - (r - a) < (a * (a - 1)) / 2 + 1 := by omega
  have h1 : rExcessVal r a b ≤ evalRMaxForA r a (-(1000000000 : Int)) := by
    have hel := maxNatRange_ge_elem (fun b => rExcessVal r a b) (r - a)
      ((a * (a - 1)) / 2 + 1) (-(1000000000 : Int)) hk_b
    have hadd : (r - a) + (b - (r - a)) = b := by omega
    rwa [hadd] at hel
  have hk_a : a - 1 < r := by omega
  have h2 : evalRMaxForA r a (-(1000000000 : Int)) ≤ evalRMaxExcess r := by
    unfold evalRMaxExcess
    have hst := maxStepRange_ge_elem (fun a0 acc => evalRMaxForA r (a0 + 1) acc)
      (fun a0 acc => maxNatRange_ge_init _ _ _ acc)
      (fun a0 _ _ h => maxNatRange_mono _ _ _ h)
      0 r (-(1000000000 : Int)) hk_a
    have ha_eq : (0 + (a - 1)) + 1 = a := by omega
    rwa [ha_eq] at hst
  exact Int.le_trans h1 h2

set_option maxRecDepth 262144 in
theorem r24_exact : evalRMaxExcess 24 = -16 := by decide
set_option maxRecDepth 262144 in
theorem r25_exact : evalRMaxExcess 25 = -33 := by decide
set_option maxRecDepth 262144 in
theorem r26_exact : evalRMaxExcess 26 = -52 := by decide
set_option maxRecDepth 262144 in
theorem r27_exact : evalRMaxExcess 27 = -73 := by decide
set_option maxRecDepth 262144 in
theorem r28_exact : evalRMaxExcess 28 = -96 := by decide
set_option maxRecDepth 262144 in
theorem r29_exact : evalRMaxExcess 29 = -121 := by decide

theorem r24_29_exact_maxima_neg :
    [24, 25, 26, 27, 28, 29].map evalRMaxExcess = [-16, -33, -52, -73, -96, -121] := by
  simp only [List.map_cons, List.map_nil, r24_exact, r25_exact, r26_exact, r27_exact, r28_exact, r29_exact]

/-- Theorem 5.4 (Complete Pillar 3 Extinction across ALL r >= 24, ALL t). -/
theorem thm_pillar3_r_ge_24_extinction (r a b : Nat) (S : Int)
    (hr : r ≥ 24) (ha1 : a ≥ 1) (har : a ≤ r) (hblo : r - a ≤ b)
    (hbhi : r < 30 → b ≤ (a * (a - 1)) / 2 + (r - a))
    (hS_nn : S ≥ 0) (hb0 : b = 0 → S = 0) (hSab : S ≤ ((a * b : Nat) : Int))
    (hquad : (2 * S - (b : Int)) * (2 * S - (b : Int)) ≤
        ((b * b + 4 * a * (a - 1) * b : Nat) : Int))
    (htot : 3 * (r : Int) * (r : Int) + 4 * (r : Int) - 16 +
        (8 * ((r : Int) + S) - 4 * (r : Int) * (1 + (a : Int) + (b : Int))) ≥ 0) :
    False := by
  by_cases hr30 : r ≥ 30
  · let d : Int := (b : Int) - ((r : Int) - (a : Int))
    have hd : d ≥ 0 := by dsimp [d]; omega
    have hb_eq : (r : Int) - (a : Int) + d = (b : Int) := by dsimp [d]; omega
    have hS_ub : (2 * S - ((r : Int) - (a : Int) + d)) * (2 * S - ((r : Int) - (a : Int) + d)) ≤
        ((r : Int) - (a : Int) + d) * ((r : Int) - (a : Int) + d) +
        4 * (a : Int) * ((a : Int) - 1) * ((r : Int) - (a : Int) + d) := by
      rw [hb_eq]
      have ha1' : ((a : Int) - 1) = ((a - 1 : Nat) : Int) := by omega
      have hcast : ((b * b + 4 * a * (a - 1) * b : Nat) : Int) =
          (b : Int) * (b : Int) + 4 * (a : Int) * ((a - 1 : Nat) : Int) * (b : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]; grind
      rw [ha1']
      omega
    have htot' : 3 * (r : Int) * (r : Int) + 4 * (r : Int) - 16 +
        (8 * ((r : Int) + S) - 4 * (r : Int) * (1 + (a : Int) + ((r : Int) - (a : Int) + d))) ≥ 0 := by
      rw [hb_eq]; exact htot
    have hneg := p3Poly_neg_of_surplus (r : Int) (a : Int) d S
      (by omega) (by omega) (by omega) hd htot' hS_ub
    have hpos := p3Poly_pos_ge_30 (r : Int) (a : Int) d (by omega) (by omega) (by omega) hd
    omega
  · have hbound : S ≤ (topSumKBound a b : Int) :=
      topSumKBound_sound a b S hS_nn hb0 hSab hquad
    have hle_ex := evalRMaxExcess_le_of_mem r a b ha1 har hblo (hbhi (by omega))
    have hex : evalRMaxExcess r < 0 := by
      have : r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [r24_exact]; omega
      · rw [r25_exact]; omega
      · rw [r26_exact]; omega
      · rw [r27_exact]; omega
      · rw [r28_exact]; omega
      · rw [r29_exact]; omega
    unfold rExcessVal at hle_ex
    dsimp only at hle_ex
    omega

end FranklHeight5
