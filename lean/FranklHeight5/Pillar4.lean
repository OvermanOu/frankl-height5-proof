import FranklHeight5.Basic
import FranklHeight5.Pillar4Certs

/- Pillar 4: Pure Kernel Verification of All 68 Finite Residual Shards (414 Farkas Leaves).
   Uses an exact O(1) closed form `sigmaH3IcUbFast` (kernel-verified equal to `sigmaH3IcUb`
   for all 1 <= r <= 23), O(M) sparse row construction `buildShardRows`, and an O(log M) binary
   `RowTrie` Farkas checker (`checkTree`), discharging all 68 shards directly in the Lean 4
   kernel (`by decide`, zero `native_decide`, zero `sorry`). -/

namespace FranklHeight5

inductive P4Orbit where
  | K_eq_3
  | K4_Star
  | K4_Triangle
  deriving DecidableEq, Repr

def pop4 (p : Nat) : Nat :=
  (if p.testBit 0 then 1 else 0) + (if p.testBit 1 then 1 else 0) +
  (if p.testBit 2 then 1 else 0) + (if p.testBit 3 then 1 else 0)

def sqrtBitLoop4 : Nat → Nat → Nat → Nat
  | 0, _, res => res
  | k + 1, n, res =>
    let cand := res + (1 <<< k)
    if cand * cand ≤ n then sqrtBitLoop4 k n cand
    else sqrtBitLoop4 k n res

def kernelSqrt4 (n : Nat) : Nat :=
  let s := if n < 1048576 then sqrtBitLoop4 10 n 0 else sqrtBitLoop4 12 n 0
  if n < (s + 1) * (s + 1) then s else n

def natFoldMax (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc =>
    let v := f k
    natFoldMax f k (if v > acc then v else acc)

theorem le_natFoldMax (f : Nat → Int) (n : Nat) (acc : Int) :
    acc ≤ natFoldMax f n acc ∧ ∀ k < n, f k ≤ natFoldMax f n acc := by
  induction n generalizing acc with
  | zero => simp [natFoldMax]
  | succ m ih =>
    dsimp only [natFoldMax]
    split
    · have ⟨h1, h2⟩ := ih (f m)
      refine ⟨by omega, fun k hk => ?_⟩
      by_cases hkm : k = m
      · subst hkm; exact h1
      · exact h2 k (by omega)
    · have ⟨h1, h2⟩ := ih acc
      refine ⟨h1, fun k hk => ?_⟩
      by_cases hkm : k = m
      · subst hkm; omega
      · exact h2 k (by omega)

theorem natFoldMax_le (f : Nat → Int) (n : Nat) (acc B : Int)
    (hacc : acc ≤ B) (hf : ∀ k < n, f k ≤ B) :
    natFoldMax f n acc ≤ B := by
  induction n generalizing acc with
  | zero => simpa [natFoldMax] using hacc
  | succ m ih =>
    dsimp only [natFoldMax]
    apply ih
    · have hm := hf m (by omega); split <;> omega
    · intro k hk; exact hf k (by omega)

def sigmaH3Term (r b a d1 : Nat) : Int :=
  let m := Nat.max d1 (a - 1)
  if r ≤ m then 0
  else
    let s1Max := r - m
    let d2 := Nat.min d1 (b + 1 - d1)
    Int.ofNat (r + d1 * s1Max + d2 * (r - s1Max))

theorem sigmaH3Term_nonneg (r b a d1 : Nat) : 0 ≤ sigmaH3Term r b a d1 := by
  unfold sigmaH3Term; dsimp only; split
  · omega
  · exact Int.natCast_nonneg _

theorem sigmaH3Term_mono_a (r b b' a d1 : Nat) (ha : 2 ≤ a) (hb : b ≤ b') :
    sigmaH3Term r b a d1 ≤ sigmaH3Term r b' 2 d1 := by
  unfold sigmaH3Term; dsimp only
  split
  · exact sigmaH3Term_nonneg r b' 2 d1
  · have hm_le : Nat.max d1 (2 - 1) ≤ Nat.max d1 (a - 1) := by
      simp only [Nat.max_def]; split <;> split <;> omega
    split
    · omega
    · apply Int.ofNat_le.mpr
      have hs_le : r - Nat.max d1 (a - 1) ≤ r - Nat.max d1 (2 - 1) := by omega
      have hs'_r : r - Nat.max d1 (2 - 1) ≤ r := by omega
      have hd2_le : Nat.min d1 (b + 1 - d1) ≤ Nat.min d1 (b' + 1 - d1) := by
        simp only [Nat.min_def]; split <;> split <;> omega
      have hd2'_d1 : Nat.min d1 (b' + 1 - d1) ≤ d1 := by
        simp only [Nat.min_def]; split <;> omega
      generalize r - Nat.max d1 (a - 1) = s at hs_le ⊢
      generalize r - Nat.max d1 (2 - 1) = s' at hs_le hs'_r ⊢
      generalize Nat.min d1 (b + 1 - d1) = d2 at hd2_le ⊢
      generalize Nat.min d1 (b' + 1 - d1) = d2' at hd2_le hd2'_d1 ⊢
      have h1 : (d1 - d2') * s ≤ (d1 - d2') * s' := Nat.mul_le_mul_left (d1 - d2') hs_le
      have h2 : d2 * (r - s) ≤ d2' * (r - s) := Nat.mul_le_mul_right (r - s) hd2_le
      have hid1 : d1 * s + d2' * (r - s) = (d1 - d2') * s + d2' * r := by
        have : d1 = (d1 - d2') + d2' := by omega
        have : r = (r - s) + s := by omega
        grind
      have hid2 : d1 * s' + d2' * (r - s') = (d1 - d2') * s' + d2' * r := by
        have : d1 = (d1 - d2') + d2' := by omega
        have : r = (r - s') + s' := by omega
        grind
      omega

def sigmaH3IcUbAux (r b a : Nat) : Int :=
  if a == 1 then
    if b ≤ r - 1 then Int.ofNat (r + b * (r - b)) else 0
  else
    natFoldMax (sigmaH3Term r b a) (Nat.min b (r - 1) + 1) 0

def sigmaH3IcUb (r z : Nat) : Int :=
  if z ≤ 1 || r == 0 then 0
  else if z == 2 then Int.ofNat r
  else
    let b := z - 2
    let aMax := Nat.min r (z - 1)
    natFoldMax (fun a0 =>
      let a := a0 + 1
      sigmaH3IcUbAux r (z - 1 - a) a) aMax (if b ≤ r - 1 then Int.ofNat (r + b * (r - b)) else 0)

def sigmaH3IcUb2 (r z : Nat) : Int :=
  if z ≤ 1 || r == 0 then 0
  else if z == 2 then Int.ofNat r
  else
    let b := z - 2
    let v1 := if b ≤ r - 1 then Int.ofNat (r + b * (r - b)) else 0
    if r ≥ 2 then max v1 (sigmaH3IcUbAux r (z - 3) 2) else v1

theorem sigmaH3IcUb_eq_2 (r z : Nat) : sigmaH3IcUb r z = sigmaH3IcUb2 r z := by
  unfold sigmaH3IcUb sigmaH3IcUb2
  by_cases h0 : (z ≤ 1 || r == 0) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (z == 2) = true
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at h0 h2
      have hz3 : z ≥ 3 := by omega
      have hr1 : r ≥ 1 := by omega
      let v1 : Int := if z - 2 ≤ r - 1 then Int.ofNat (r + (z - 2) * (r - (z - 2))) else 0
      change natFoldMax (fun a0 => sigmaH3IcUbAux r (z - 1 - (a0 + 1)) (a0 + 1)) (Nat.min r (z - 1)) v1 =
        if r ≥ 2 then max v1 (sigmaH3IcUbAux r (z - 3) 2) else v1
      by_cases hr_ge2 : r ≥ 2
      · simp only [hr_ge2, ↓reduceIte]
        have hamax_ge2 : 2 ≤ Nat.min r (z - 1) := by simp only [Nat.min_def]; split <;> omega
        apply Int.le_antisymm
        · apply natFoldMax_le
          · exact Int.le_max_left _ _
          · intro a0 _
            by_cases ha0_zero : a0 = 0
            · subst ha0_zero
              have haux : sigmaH3IcUbAux r (z - 1 - 1) 1 = v1 := by
                dsimp only [v1, sigmaH3IcUbAux]; rw [show z - 1 - 1 = z - 2 from by omega]; rfl
              rw [haux]; exact Int.le_max_left _ _
            · apply Int.le_trans _ (Int.le_max_right _ _)
              have ha2 : a0 + 1 ≥ 2 := by omega
              have hneq : (a0 + 1 == 1) = false := by simp [beq_eq_false_iff_ne]; omega
              unfold sigmaH3IcUbAux
              simp only [hneq, Bool.false_eq_true, ↓reduceIte, show (2 == 1) = false from rfl]
              apply natFoldMax_le
              · exact (le_natFoldMax _ _ 0).1
              · intro d1 hd1
                have hd1' : d1 < Nat.min (z - 3) (r - 1) + 1 := by
                  simp only [Nat.min_def] at hd1 ⊢; split at hd1 <;> split <;> omega
                exact Int.le_trans (sigmaH3Term_mono_a r _ _ (a0 + 1) d1 ha2 (by omega))
                  ((le_natFoldMax _ _ 0).2 d1 hd1')
        · apply Int.max_le.mpr
          refine ⟨(le_natFoldMax _ _ v1).1, ?_⟩
          have h1 := (le_natFoldMax (fun a0 => sigmaH3IcUbAux r (z - 1 - (a0 + 1)) (a0 + 1))
            (Nat.min r (z - 1)) v1).2 1 (by omega)
          simpa [show z - 1 - 2 = z - 3 from by omega] using h1
      · simp only [hr_ge2, ↓reduceIte]
        have hr_eq1 : r = 1 := by omega
        subst hr_eq1
        have hmin1 : Nat.min 1 (z - 1) = 1 := by simp only [Nat.min_def]; split <;> omega
        rw [hmin1]
        dsimp only [natFoldMax]
        have haux1 : sigmaH3IcUbAux 1 (z - 1 - (0 + 1)) (0 + 1) = v1 := by
          dsimp only [v1, sigmaH3IcUbAux]; rw [show z - 1 - 1 = z - 2 from by omega]; rfl
        split <;> omega

def sigmaH3IcUbFast (r z : Nat) : Int :=
  if z ≤ 1 || r == 0 then 0
  else if z == 2 then Int.ofNat r
  else
    let b1 := z - 2
    let best0 : Int := if b1 ≤ r - 1 then Int.ofNat (r + b1 * (r - b1)) else 0
    if r ≥ 2 && z ≥ 3 then
      let b2 := z - 3
      let best1 : Int := max best0 (Int.ofNat r)
      let hi := Nat.min b2 (r - 1)
      let mid := Nat.min hi ((b2 + 1) / 2)
      let best2 : Int := if mid ≥ 1 then max best1 (Int.ofNat (r + mid * r)) else best1
      let lo2 := (b2 + 1) / 2 + 1
      if lo2 ≤ hi then
        let cand := fun d1 =>
          if lo2 ≤ d1 && d1 ≤ hi then Int.ofNat (r + d1 * (r + b2 + 1 - 2 * d1)) else 0
        let num := r + b2 + 1
        max best2 (max (cand lo2) (max (cand hi)
          (max (cand (num / 4)) (max (cand ((num + 1) / 4))
            (max (cand ((num + 2) / 4)) (cand ((num + 3) / 4)))))))
      else best2
    else best0

def sigmaTopFiberUb (r z : Nat) : Int :=
  if z ≤ r || r == 0 then 0
  else
    natFoldMax (fun a0 =>
      let a := a0 + 1
      let b := z - 1 - a
      if b + a < r then 0
      else if b == 0 then Int.ofNat r
      else
        let disc := b * b + 4 * a * (a - 1) * b
        let sk := Nat.min (a * b) ((b + kernelSqrt4 disc) / 2)
        Int.ofNat (r + sk)) r 0

def lowFiberUb (r z : Nat) : Int :=
  if z == 0 then 0
  else if z == 1 then if r ≥ 1 then Int.ofNat (r - 1) else 0
  else if z == 2 then if 2 * r ≥ 3 then Int.ofNat (2 * r - 3) else 0
  else
    let v : Int := Int.ofNat z * Int.ofNat r - Int.ofNat ((z - 1) * (z - 1))
    if v ≥ 0 then v else 0

def popHull : List (Int × Int) → Int × Int → List (Int × Int)
  | p2 :: p1 :: rest, p =>
    if (p2.1 - p1.1) * (p.2 - p1.2) - (p2.2 - p1.2) * (p.1 - p1.1) ≥ 0 then
      popHull (p1 :: rest) p
    else
      p :: p2 :: p1 :: rest
  | acc, p => p :: acc

def zipPairs {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: zipPairs (b :: rest)
  | _ => []

def upperHullSegs (pts : List (Int × Int)) : List ((Int × Int) × (Int × Int)) :=
  if pts.length ≤ 1 then []
  else zipPairs (pts.foldl popHull []).reverse

def secantDominatesAll (pts : List (Int × Int)) (segs : List ((Int × Int) × (Int × Int))) : Bool :=
  segs.all (fun ((x1, y1), (x2, y2)) =>
    let dx := x2 - x1
    let dy := y2 - y1
    (dx > 0) && pts.all (fun (x, y) => dx * y ≤ dx * y1 + dy * (x - x1)))

def sigmaTopCand (r M amax a : Nat) : Int :=
  if 1 ≤ a && a ≤ amax then
    let b := M - a
    if b == 0 then Int.ofNat r
    else
      let disc := b * b + 4 * a * (a - 1) * b
      let sk := Nat.min (a * b) ((b + kernelSqrt4 disc) / 2)
      Int.ofNat (r + sk)
  else 0

def sigmaTopFiberUbFast (r z : Nat) : Int :=
  if z ≤ r || r == 0 then 0
  else
    let M := z - 1
    let amax := Nat.min r M
    let c1 := sigmaTopCand r M amax amax
    let a2 := (2 * M) / 3
    let c2 := if a2 < amax then sigmaTopCand r M amax a2 else 0
    let c3 := if a2 ≥ 1 && a2 - 1 < amax then sigmaTopCand r M amax (a2 - 1) else 0
    max c1 (max c2 c3)

def exactFtTCeiling (n : Nat) (mode : P4Orbit) : Int :=
  let sCrit := match mode with | .K_eq_3 => 3 | _ => 4
  let r := n - sCrit
  let ubH3 := 1 + r + (r * (r - 1)) / 2
  match mode with
  | .K_eq_3 => Int.ofNat (((r + 1) + 7 * ubH3) / 2)
  | _ => Int.ofNat ((1 + 4 * (r + 1) + 11 * ubH3) / 2)

structure SparseRow where
  pairs : List (Nat × Int)
  rhs : Int
  deriving Repr, DecidableEq

def rowLe (pairs : List (Nat × Int)) (rhs : Int) : SparseRow :=
  { pairs := pairs, rhs := rhs }

def rowGe (pairs : List (Nat × Int)) (rhs : Int) : SparseRow :=
  { pairs := pairs.map (fun (k, v) => (k, -v)), rhs := -rhs }

def rowsEq (pairs : List (Nat × Int)) (rhs : Int) : List SparseRow :=
  [rowLe pairs rhs, rowGe pairs rhs]

def c2Idx3 (p : Nat) : Nat := 16 + p

def c2Idx4 (p : Nat) : Nat :=
  match p with
  | 3 => 33 | 5 => 34 | 6 => 35 | 7 => 36 | 9 => 37
  | 10 => 38 | 11 => 39 | 12 => 40 | 13 => 41 | 14 => 42 | _ => 43

def buildShardRows (n : Nat) (mode : P4Orbit) : List SparseRow :=
  let sCrit := match mode with | .K_eq_3 => 3 | _ => 4
  let r := n - sCrit
  let rInt : Int := Int.ofNat r
  let numP := 1 <<< sCrit
  let km := numP - 1
  let p2 := (r * (r - 1)) / 2
  let p2Int : Int := Int.ofNat p2
  let ubH3 := 1 + r + p2
  let ubH3Int : Int := Int.ofNat ubH3
  let zfIdx (p : Nat) : Nat := 1 + p
  let sigIdx (p : Nat) : Nat := 1 + numP + p
  let c2Idx (p : Nat) : Nat := match mode with | .K_eq_3 => c2Idx3 p | _ => c2Idx4 p
  let vIdx (idx : Nat) : Nat := 24 + idx
  let tLo : Int := Int.ofNat (2 * n - 1)
  let tHi : Int := exactFtTCeiling n mode

  let r0 : List SparseRow := [rowGe [(0, 1)] tLo, rowLe [(0, 1)] tHi]
  let r1 : List SparseRow :=
    match mode with
    | .K_eq_3 =>
      let z0Max : Int := if r == 2 then 1 else Int.ofNat (r + 1)
      [rowGe [(zfIdx 0, 1)] 0, rowLe [(zfIdx 0, 1)] z0Max] ++
      ((List.range 6).flatMap (fun i =>
        let p := i + 1
        [rowGe [(zfIdx p, 1)] 1, rowLe [(zfIdx p, 1)] ubH3Int])) ++
      [rowGe [(zfIdx 7, 1)] (rInt + 1), rowLe [(zfIdx 7, 1)] ubH3Int]
    | _ =>
      [rowGe [(zfIdx 0, 1)] 0, rowLe [(zfIdx 0, 1)] 1] ++
      ((List.range 15).flatMap (fun i =>
        let p := i + 1
        let pc := pop4 p
        if pc == 1 then [rowGe [(zfIdx p, 1)] 0, rowLe [(zfIdx p, 1)] (rInt + 1)]
        else if pc == 2 || pc == 3 then [rowGe [(zfIdx p, 1)] 1, rowLe [(zfIdx p, 1)] ubH3Int]
        else [rowGe [(zfIdx p, 1)] (rInt + 1), rowLe [(zfIdx p, 1)] ubH3Int]))

  let rBalSum := rowsEq (((List.range numP).map (fun p => (zfIdx p, (1 : Int)))) ++ [(0, -2)]) 0
  let rBalBits := (List.range sCrit).flatMap (fun bit =>
    let ps := ((List.range numP).filter (fun p => ((p >>> bit) &&& 1) == 1)).map (fun p => (zfIdx p, (1 : Int)))
    rowsEq (ps ++ [(0, -1)]) 0)

  let sigPts := ((List.range ubH3).map (fun i => i + 1)).map (fun z => (Int.ofNat z, sigmaH3IcUbFast r z))
  let sigSegs := upperHullSegs sigPts
  let topCount := if ubH3 ≥ r + 1 then ubH3 - r else 0
  let topPts := ((List.range topCount).map (fun i => r + 1 + i)).map (fun z => (Int.ofNat z, sigmaTopFiberUbFast r z))
  let topSegs := upperHullSegs topPts
  let lowPts := (List.range (r + 2)).map (fun z => (Int.ofNat z, lowFiberUb r z))
  let lowSegs := upperHullSegs lowPts

  let rFibers := (List.range numP).flatMap (fun p =>
    let pc := pop4 p
    let head := [rowGe [(sigIdx p, 1)] 0]
    if p == 0 then
      match mode with
      | .K_eq_3 =>
        if r == 2 then head ++ rowsEq [(sigIdx 0, 1)] 0
        else head ++ [rowLe [(sigIdx 0, 1), (zfIdx 0, -rInt)] 0, rowLe [(sigIdx 0, 1)] rInt]
      | _ =>
        let rSub2 : Int := if r ≥ 2 then Int.ofNat (r - 2) else 0
        head ++ [rowLe [(sigIdx 0, 1), (zfIdx 0, -rSub2)] 0]
    else if pc ≤ sCrit - 3 then
      head ++ (lowSegs.map (fun ((x1, y1), (x2, y2)) =>
        let dx := x2 - x1; let dy := y2 - y1
        rowLe [(sigIdx p, dx), (zfIdx p, -dy)] (dx * y1 - dy * x1)))
    else
      let segs := if p == km then topSegs else sigSegs
      let base2 := head ++ [
        rowGe [(c2Idx p, 1)] 0,
        rowLe [(c2Idx p, 1)] p2Int,
        rowLe [(c2Idx p, 1), (zfIdx p, -p2Int)] (-p2Int),
        rowLe [(sigIdx p, 1), (zfIdx p, -1), (c2Idx p, -1)] (-1)
      ]
      let base3 :=
        if segs.isEmpty then
          let ub0 := if p == km then sigmaTopFiberUbFast r (r + 1) else sigmaH3IcUbFast r 1
          base2 ++ [rowLe [(sigIdx p, 1)] ub0]
        else base2
      base3 ++ (segs.map (fun ((x1, y1), (x2, y2)) =>
        let dx := x2 - x1; let dy := y2 - y1
        rowLe [(sigIdx p, dx), (zfIdx p, -dy)] (dx * y1 - dy * x1))))

  let rOrbit : List SparseRow :=
    match mode with
    | .K_eq_3 =>
      let rv := (List.range 8).flatMap (fun idx =>
        [rowGe [(vIdx idx, 1)] 0, rowLe [(vIdx idx, 1)] p2Int])
      let rvSum := rowsEq ((List.range 8).map (fun idx => (vIdx idx, (1 : Int)))) p2Int
      let r124 := [1, 2, 4].flatMap (fun p =>
        let vs := ((List.range 8).filter (fun idx => (idx &&& p) != 0)).map (fun idx => (vIdx idx, (-1 : Int)))
        rowsEq ([(c2Idx p, 1)] ++ vs) 0)
      let r356 := [3, 5, 6].flatMap (fun p =>
        let vs := ((List.range 8).filter (fun idx => (idx &&& p) == p)).map (fun idx => (vIdx idx, (-1 : Int)))
        rowsEq ([(c2Idx p, 1)] ++ vs) 0)
      let r7 := rowsEq [(c2Idx 7, 1), (vIdx 7, -1)] 0
      rv ++ rvSum ++ r124 ++ r356 ++ r7
    | _ =>
      let ge := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
      let rVenn := (List.range ge.length).flatMap (fun i =>
        let p := ge.getD i 0
        ((List.range ge.length).filter (fun j => j > i)).flatMap (fun j =>
          let q := ge.getD j 0
          let u := p ||| q
          if u != p && u != q then
            [rowLe [(c2Idx p, 1), (c2Idx q, 1), (c2Idx u, -1)] p2Int]
          else []))
      let r15 := [rowLe [(c2Idx 7, 1), (c2Idx 11, 1), (c2Idx 13, 1), (c2Idx 14, 1), (c2Idx 15, -3)] p2Int]
      let rTops := [7, 11, 13, 14].map (fun top =>
        let w2s := (ge.filter (fun p => pop4 p == 2 && (p &&& top) == p)).map (fun p => (c2Idx p, (1 : Int)))
        rowLe (w2s ++ [(c2Idx top, -2)]) p2Int)
      let rN20a := (List.range 4).flatMap (fun i =>
        ((List.range 4).filter (fun j => j > i)).map (fun j =>
          rowGe [(zfIdx ((1 <<< i) ||| (1 <<< j)), 1), (zfIdx (1 <<< i), -1), (zfIdx (1 <<< j), -1)] (-rInt - 1)))
      let rN19b :=
        match mode with
        | .K4_Triangle => [1, 2, 4].map (fun q => rowLe [(zfIdx q, 1), (zfIdx (q ||| 8), -1)] 0)
        | _ =>
          ([2, 4, 8].map (fun q => rowLe [(zfIdx 1, 1), (zfIdx (1 ||| q), -1)] 0)) ++
          ([2, 4, 8].flatMap (fun a =>
            [2, 4, 8].flatMap (fun b =>
              if a != b then [rowLe [(zfIdx a, 1), (zfIdx (a ||| b), -1), (zfIdx (1 ||| a ||| b), -1)] (-1)]
              else [])))
      rVenn ++ r15 ++ rTops ++ rN20a ++ rN19b

  let rAvoid := [rowLe ([(0, rInt)] ++ (List.range numP).map (fun p => (sigIdx p, -1))) 0]
  r0 ++ r1 ++ rBalSum ++ rBalBits ++ rFibers ++ rOrbit ++ rAvoid

/-! ## Binary RowTrie & Sparse Farkas Checker -/

inductive RowTrie where
  | empty : RowTrie
  | node (val : Option SparseRow) (bit0 bit1 : RowTrie) : RowTrie
  deriving Repr

def trieGet : Nat → Nat → RowTrie → Option SparseRow
  | _, _, .empty => none
  | 0, _, .node v _ _ => v
  | fuel + 1, idx, .node v b0 b1 =>
    if idx == 0 then v
    else if (idx &&& 1) == 0 then trieGet fuel (idx >>> 1) b0
    else trieGet fuel (idx >>> 1) b1

def trieInsert : Nat → Nat → SparseRow → RowTrie → RowTrie
  | 0, _, r, .empty => .node (some r) .empty .empty
  | 0, _, r, .node _ b0 b1 => .node (some r) b0 b1
  | fuel + 1, idx, r, .empty =>
    if idx == 0 then .node (some r) .empty .empty
    else if (idx &&& 1) == 0 then .node none (trieInsert fuel (idx >>> 1) r .empty) .empty
    else .node none .empty (trieInsert fuel (idx >>> 1) r .empty)
  | fuel + 1, idx, r, .node v b0 b1 =>
    if idx == 0 then .node (some r) b0 b1
    else if (idx &&& 1) == 0 then .node v (trieInsert fuel (idx >>> 1) r b0) b1
    else .node v b0 (trieInsert fuel (idx >>> 1) r b1)

def insertFrom : Nat → RowTrie → List SparseRow → RowTrie × Nat
  | idx, tr, [] => (tr, idx)
  | idx, tr, r :: rest => insertFrom (idx + 1) (trieInsert 12 idx r tr) rest

def buildRowTrie (rows : List SparseRow) : RowTrie × Nat :=
  insertFrom 0 .empty rows

def addAtIdx : List Int → Nat → Int → List Int
  | [], _, _ => []
  | a :: as, 0, d => (a + d) :: as
  | a :: as, j + 1, d => a :: addAtIdx as j d

def addSparseScaled (w : Int) : List (Nat × Int) → List Int → List Int
  | [], acc => acc
  | (j, c) :: rest, acc => addSparseScaled w rest (addAtIdx acc j (w * c))

def checkLeafAux (trie : RowTrie) (accC : List Int) (accR : Int) : List (Nat × Int) → Bool
  | [] => (accC.all (· == 0)) && (accR < 0)
  | (idx, w) :: rest =>
    if w > 0 then
      match trieGet 12 idx trie with
      | none => false
      | some row => checkLeafAux trie (addSparseScaled w row.pairs accC) (accR + w * row.rhs) rest
    else false

def checkLeaf (numVars : Nat) (trie : RowTrie) (weights : List (Nat × Int)) : Bool :=
  !weights.isEmpty && checkLeafAux trie (List.replicate numVars 0) 0 weights

mutual
  def checkTree (expectedR numVars : Nat) (trie : RowTrie) (nextIdx : Nat) : CertTree → Bool
    | .leaf weights => checkLeaf numVars trie weights
    | .splitVar j b l r =>
      (j < numVars) &&
      checkTree expectedR numVars (trieInsert 12 nextIdx (rowLe [(j, 1)] b) trie) (nextIdx + 1) l &&
      checkTree expectedR numVars (trieInsert 12 nextIdx (rowLe [(j, -1)] (-(b + 1))) trie) (nextIdx + 1) r
    | .splitProd35 r branches =>
      (numVars == 32) && (r == expectedR) && (r ≥ 1) && (branches.length == r) &&
      checkProd35Branches expectedR r trie nextIdx 1 branches

  def checkProd35Branches (expectedR r : Nat) (trie : RowTrie) (nextIdx aNat : Nat) : List CertTree → Bool
    | [] => aNat == r + 1
    | br :: rest =>
      let a : Int := Int.ofNat aNat
      let tr1 := trieInsert 12 nextIdx (rowLe [(4, -1)] (-(a + 1))) trie
      let tr2 := trieInsert 12 (nextIdx + 1) (rowLe [(6, -a)] (-(Int.ofNat r + a))) tr1
      checkTree expectedR 32 tr2 (nextIdx + 2) br && checkProd35Branches expectedR r trie nextIdx (aNat + 1) rest
end

/-! ## Soundness Proofs (`0 sorry`, zero `native_decide`) -/

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def evalSparse : List (Nat × Int) → List Int → Int
  | [], _ => 0
  | (j, c) :: rest, xs => c * xs.getD j 0 + evalSparse rest xs

def RowSat (r : SparseRow) (xs : List Int) : Prop :=
  (∀ p ∈ r.pairs, p.1 < xs.length) ∧ evalSparse r.pairs xs ≤ r.rhs

def RowsSat (rows : List SparseRow) (xs : List Int) : Prop :=
  ∀ r ∈ rows, RowSat r xs

def TrieSat (xs : List Int) : RowTrie → Prop
  | .empty => True
  | .node v b0 b1 =>
    (match v with | none => True | some r => RowSat r xs) ∧ TrieSat xs b0 ∧ TrieSat xs b1

theorem addAtIdx_length (acc : List Int) (j : Nat) (d : Int) :
    (addAtIdx acc j d).length = acc.length := by
  induction acc generalizing j with
  | nil => simp [addAtIdx]
  | cons a t ih =>
    cases j with
    | zero => simp [addAtIdx]
    | succ k => simp [addAtIdx, ih k]

theorem dot_addAtIdx (acc xs : List Int) (j : Nat) (d : Int)
    (hlen : acc.length = xs.length) (hj : j < xs.length) :
    dot (addAtIdx acc j d) xs = dot acc xs + d * xs.getD j 0 := by
  induction acc generalizing xs j with
  | nil => cases xs <;> simp at hlen hj
  | cons a atail ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xtail =>
      simp only [List.length_cons] at hlen hj
      cases j with
      | zero => simp only [addAtIdx, dot, List.getD, List.getElem?_cons_zero, Option.getD_some]; grind
      | succ k =>
        simp only [addAtIdx, dot, List.getD, List.getElem?_cons_succ]
        have iht := ih xtail k (by omega) (by omega)
        simp only [List.getD] at iht
        omega

theorem dot_addSparseScaled (w : Int) (pairs : List (Nat × Int)) (acc xs : List Int)
    (hp : ∀ p ∈ pairs, p.1 < xs.length) (hlen : acc.length = xs.length) :
    (addSparseScaled w pairs acc).length = xs.length ∧
    dot (addSparseScaled w pairs acc) xs = dot acc xs + w * evalSparse pairs xs := by
  induction pairs generalizing acc with
  | nil => simp [addSparseScaled, evalSparse, hlen]
  | cons p rest ih =>
    rcases p with ⟨j, c⟩
    have hj : j < xs.length := hp (j, c) (by simp)
    have hrest : ∀ q ∈ rest, q.1 < xs.length := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hnext := addAtIdx_length acc j (w * c)
    have hrec := ih (addAtIdx acc j (w * c)) hrest (by omega)
    have hdot := dot_addAtIdx acc xs j (w * c) hlen hj
    simp only [addSparseScaled, evalSparse]
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2, hdot]
    grind

theorem dot_allZero (cs xs : List Int) (hz : cs.all (· == 0) = true) : dot cs xs = 0 := by
  induction cs generalizing xs with
  | nil => simp [dot]
  | cons c cs ih =>
    cases xs with
    | nil => simp [dot]
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
      simp only [dot, hz.1, Int.zero_mul, Int.zero_add]
      exact ih xs hz.2

theorem dot_replicate_zero (n : Nat) (xs : List Int) : dot (List.replicate n 0) xs = 0 := by
  apply dot_allZero
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem trieGet_sat (fuel idx : Nat) (t : RowTrie) (xs : List Int) (r : SparseRow)
    (ht : TrieSat xs t) (hg : trieGet fuel idx t = some r) : RowSat r xs := by
  induction fuel generalizing idx t with
  | zero =>
    cases t with
    | empty => simp [trieGet] at hg
    | node v b0 b1 =>
      simp only [trieGet] at hg
      cases v with
      | none => simp at hg
      | some rv =>
        simp only [Option.some.injEq] at hg; subst hg; exact ht.1
  | succ k ih =>
    cases t with
    | empty => simp [trieGet] at hg
    | node v b0 b1 =>
      simp only [trieGet] at hg
      split at hg
      · cases v with
        | none => simp at hg
        | some rv => simp only [Option.some.injEq] at hg; subst hg; exact ht.1
      · split at hg
        · exact ih (idx >>> 1) b0 ht.2.1 hg
        · exact ih (idx >>> 1) b1 ht.2.2 hg

theorem trieInsert_sat (fuel idx : Nat) (r : SparseRow) (t : RowTrie) (xs : List Int)
    (ht : TrieSat xs t) (hr : RowSat r xs) : TrieSat xs (trieInsert fuel idx r t) := by
  induction fuel generalizing idx t with
  | zero =>
    cases t with
    | empty => simp [trieInsert, TrieSat, hr]
    | node _ b0 b1 => simp [trieInsert, TrieSat, hr, ht.2.1, ht.2.2]
  | succ k ih =>
    cases t with
    | empty =>
      simp only [trieInsert]
      split
      · simp [TrieSat, hr]
      · split
        · exact ⟨trivial, ih (idx >>> 1) .empty trivial, trivial⟩
        · exact ⟨trivial, trivial, ih (idx >>> 1) .empty trivial⟩
    | node v b0 b1 =>
      simp only [trieInsert]
      split
      · exact ⟨hr, ht.2.1, ht.2.2⟩
      · split
        · exact ⟨ht.1, ih (idx >>> 1) b0 ht.2.1, ht.2.2⟩
        · exact ⟨ht.1, ht.2.1, ih (idx >>> 1) b1 ht.2.2⟩

theorem insertFrom_sat (rows : List SparseRow) (idx : Nat) (tr : RowTrie) (xs : List Int)
    (ht : TrieSat xs tr) (hs : RowsSat rows xs) : TrieSat xs (insertFrom idx tr rows).1 := by
  induction rows generalizing idx tr with
  | nil => exact ht
  | cons r rest ih =>
    simp only [insertFrom]
    exact ih (idx + 1) (trieInsert 12 idx r tr)
      (trieInsert_sat 12 idx r tr xs ht (hs r (by simp)))
      (fun q hq => hs q (List.mem_cons_of_mem r hq))

theorem buildRowTrie_sat (rows : List SparseRow) (xs : List Int) (hs : RowsSat rows xs) :
    TrieSat xs (buildRowTrie rows).1 :=
  insertFrom_sat rows 0 .empty xs trivial hs

theorem checkLeafAux_sound (trie : RowTrie) (weights : List (Nat × Int))
    (xs accC : List Int) (accR : Int)
    (hlen : accC.length = xs.length) (hacc : dot accC xs ≤ accR)
    (hsat : TrieSat xs trie)
    (hchk : checkLeafAux trie accC accR weights = true) : False := by
  induction weights generalizing accC accR with
  | nil =>
    simp only [checkLeafAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have h0 := dot_allZero accC xs hchk.1
    omega
  | cons p rest ih =>
    rcases p with ⟨idx, w⟩
    simp only [checkLeafAux] at hchk
    split at hchk
    · rename_i hw
      cases hg : trieGet 12 idx trie with
      | none => rw [hg] at hchk; simp at hchk
      | some row =>
        rw [hg] at hchk
        have hrs := trieGet_sat 12 idx trie xs row hsat hg
        have hup := dot_addSparseScaled w row.pairs accC xs hrs.1 hlen
        have hmul : w * evalSparse row.pairs xs ≤ w * row.rhs :=
          Int.mul_le_mul_of_nonneg_left hrs.2 (by omega)
        exact ih (addSparseScaled w row.pairs accC) (accR + w * row.rhs) hup.1 (by omega) hchk
    · simp at hchk

theorem checkLeaf_sound (numVars : Nat) (trie : RowTrie) (weights : List (Nat × Int))
    (xs : List Int) (hxlen : xs.length = numVars) (hsat : TrieSat xs trie)
    (hchk : checkLeaf numVars trie weights = true) : False := by
  unfold checkLeaf at hchk
  simp only [Bool.and_eq_true] at hchk
  exact checkLeafAux_sound trie weights xs (List.replicate numVars 0) 0
    (by simp [hxlen]) (by rw [dot_replicate_zero]; omega) hsat hchk.2

theorem prod35_branch_exists (r : Nat) (xs : List Int)
    (hr : r ≥ 1) (hlen : xs.length = 32)
    (hz3 : xs.getD 4 0 ≥ 1) (_hz5 : xs.getD 6 0 ≥ 1)
    (hprod : (xs.getD 4 0 - 1) * (xs.getD 6 0 - 1) ≥ Int.ofNat r) :
    ∃ aNat : Nat, 1 ≤ aNat ∧ aNat ≤ r ∧
      RowSat (rowLe [(4, -1)] (-(Int.ofNat aNat + 1))) xs ∧
      RowSat (rowLe [(6, -Int.ofNat aNat)] (-(Int.ofNat r + Int.ofNat aNat))) xs := by
  simp only [Int.ofNat_eq_natCast] at *
  let z3m := xs.getD 4 0 - 1
  let z5m := xs.getD 6 0 - 1
  have hz3_pos : z3m ≥ 1 := by
    by_cases hz3_zero : z3m = 0
    · exfalso
      have h0 : z3m * z5m = 0 := by rw [hz3_zero, Int.zero_mul]
      change z3m * z5m ≥ (r : Int) at hprod
      rw [h0] at hprod
      omega
    · dsimp [z3m]; omega
  let aNat : Nat := if z3m.toNat ≤ r then z3m.toNat else r
  have hz3_tonat : (z3m.toNat : Int) = z3m := by omega
  have ha_ge1 : 1 ≤ aNat := by dsimp [aNat]; split <;> omega
  have ha_ler : aNat ≤ r := by dsimp [aNat]; split <;> omega
  have hz3_ge : xs.getD 4 0 ≥ (aNat : Int) + 1 := by dsimp [aNat, z3m] at *; split <;> omega
  have ha_z5 : (aNat : Int) * z5m ≥ (r : Int) := by
    by_cases hcase : z3m.toNat ≤ r
    · have heq : (aNat : Int) = z3m := by dsimp [aNat]; split <;> omega
      rw [heq]; exact hprod
    · have heq : (aNat : Int) = (r : Int) := by dsimp [aNat]; split <;> omega
      have hz5_ge1 : z5m ≥ 1 := by
        by_cases hzero : z5m ≤ 0
        · exfalso
          have hle : z3m * z5m ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : z3m ≥ 0) hzero
          change z3m * z5m ≥ (r : Int) at hprod
          have hbad : (r : Int) ≤ 0 := Int.le_trans hprod hle
          omega
        · omega
      rw [heq]
      have := Int.mul_le_mul_of_nonneg_left hz5_ge1 (by omega : (r : Int) ≥ 0)
      omega
  have hz5_ge : (aNat : Int) * xs.getD 6 0 ≥ (r : Int) + (aNat : Int) := by
    have heq : (aNat : Int) * xs.getD 6 0 = (aNat : Int) * z5m + (aNat : Int) := by
      dsimp [z5m]; grind
    omega
  refine ⟨aNat, ha_ge1, ha_ler, ?_, ?_⟩
  · refine ⟨fun p hp => by simp only [rowLe, List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; omega, ?_⟩
    simp only [rowLe, evalSparse]; grind
  · refine ⟨fun p hp => by simp only [rowLe, List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; omega, ?_⟩
    simp only [rowLe, evalSparse]; grind

theorem checkProd35Branches_mem (expectedR r : Nat) (trie : RowTrie) (nextIdx aNat idx : Nat) (branches : List CertTree)
    (hge : aNat ≤ idx) (hlt : idx < aNat + branches.length)
    (hchk : checkProd35Branches expectedR r trie nextIdx aNat branches = true) :
    ∃ br ∈ branches,
      let tr1 := trieInsert 12 nextIdx (rowLe [(4, -1)] (-(Int.ofNat idx + 1))) trie
      let tr2 := trieInsert 12 (nextIdx + 1) (rowLe [(6, -Int.ofNat idx)] (-(Int.ofNat r + Int.ofNat idx))) tr1
      checkTree expectedR 32 tr2 (nextIdx + 2) br = true := by
  induction branches generalizing aNat with
  | nil => simp at hlt; omega
  | cons b0 bt ih =>
    simp only [checkProd35Branches, Bool.and_eq_true] at hchk
    by_cases heq : idx = aNat
    · subst heq; exact ⟨b0, by simp, hchk.1⟩
    · obtain ⟨br, hmem, hbc⟩ := ih (aNat + 1) (by omega) (by simp at hlt; omega) hchk.2
      exact ⟨br, List.mem_cons_of_mem b0 hmem, hbc⟩

theorem checkTree_sound (expectedR : Nat) (tree : CertTree) (numVars : Nat) (trie : RowTrie) (nextIdx : Nat) (xs : List Int)
    (hxlen : xs.length = numVars) (hsat : TrieSat xs trie)
    (hp35 : numVars = 32 → xs.getD 4 0 ≥ 1 ∧ xs.getD 6 0 ≥ 1 ∧
      (xs.getD 4 0 - 1) * (xs.getD 6 0 - 1) ≥ Int.ofNat expectedR)
    (hchk : checkTree expectedR numVars trie nextIdx tree = true) : False := by
  match tree with
  | .leaf weights =>
    exact checkLeaf_sound numVars trie weights xs hxlen hsat hchk
  | .splitVar j b l r =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hj : j < numVars := hchk.1.1
    by_cases hle : xs.getD j 0 ≤ b
    · have hrs : RowSat (rowLe [(j, 1)] b) xs := by
        refine ⟨fun p hp => by simp only [rowLe, List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; omega, ?_⟩
        simp only [rowLe, evalSparse]; grind
      exact checkTree_sound expectedR l numVars _ (nextIdx + 1) xs hxlen
        (trieInsert_sat 12 nextIdx _ trie xs hsat hrs) hp35 hchk.1.2
    · have hrs : RowSat (rowLe [(j, -1)] (-(b + 1))) xs := by
        refine ⟨fun p hp => by simp only [rowLe, List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; omega, ?_⟩
        simp only [rowLe, evalSparse]; grind
      exact checkTree_sound expectedR r numVars _ (nextIdx + 1) xs hxlen
        (trieInsert_sat 12 nextIdx _ trie xs hsat hrs) hp35 hchk.2
  | .splitProd35 r branches =>
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hnv, hrex⟩, hr1⟩, hlen⟩, hbr⟩ := hchk
    subst hnv
    subst hrex
    obtain ⟨hz3, hz5, hprod⟩ := hp35 rfl
    obtain ⟨aNat, ha1, _, ha_sat1, ha_sat2⟩ := prod35_branch_exists r xs hr1 hxlen hz3 hz5 hprod
    obtain ⟨br, hmem_br, hbr_chk⟩ := checkProd35Branches_mem r r trie nextIdx 1 aNat branches ha1 (by omega) hbr
    have hsat1 := trieInsert_sat 12 nextIdx _ trie xs hsat ha_sat1
    have hsat2 := trieInsert_sat 12 (nextIdx + 1) _ _ xs hsat1 ha_sat2
    have _hlt_sz : sizeOf br < sizeOf (CertTree.splitProd35 r branches) := by
      have h1 := List.sizeOf_lt_of_mem hmem_br
      simp only [CertTree.splitProd35.sizeOf_spec]
      omega
    exact checkTree_sound r br 32 _ (nextIdx + 2) xs hxlen hsat2 hp35 hbr_chk
termination_by sizeOf tree

theorem secantDominatesAll_sound (pts : List (Int × Int))
    (segs : List ((Int × Int) × (Int × Int)))
    (hdom : secantDominatesAll pts segs = true)
    {x y : Int} (hpt : (x, y) ∈ pts) {sig : Int} (hsig : sig ≤ y)
    {p1 p2 : Int × Int} (hseg : (p1, p2) ∈ segs) :
    (p2.1 - p1.1) * sig - (p2.2 - p1.2) * x ≤
      (p2.1 - p1.1) * p1.2 - (p2.2 - p1.2) * p1.1 := by
  unfold secantDominatesAll at hdom
  have hs := (List.all_eq_true.mp hdom) (p1, p2) hseg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  have hp := (List.all_eq_true.mp hs.2) (x, y) hpt
  simp only [decide_eq_true_eq] at hp
  have hmul : (p2.1 - p1.1) * sig ≤ (p2.1 - p1.1) * y :=
    Int.mul_le_mul_of_nonneg_left hsig (by omega)
  have hrew : (p2.2 - p1.2) * (x - p1.1) = (p2.2 - p1.2) * x - (p2.2 - p1.2) * p1.1 := by grind
  omega

/-! ## Kernel Verification of Hulls, Closed-Form Equivalence, and All 68 Shards -/

def checkHullForR (r : Nat) : Bool :=
  let p2 := (r * (r - 1)) / 2
  let ubH3 := 1 + r + p2
  let sigPts := ((List.range ubH3).map (fun i => i + 1)).map (fun z => (Int.ofNat z, sigmaH3IcUbFast r z))
  let topCount := if ubH3 ≥ r + 1 then ubH3 - r else 0
  let topPts := ((List.range topCount).map (fun i => r + 1 + i)).map (fun z => (Int.ofNat z, sigmaTopFiberUbFast r z))
  let lowPts := (List.range (r + 2)).map (fun z => (Int.ofNat z, lowFiberUb r z))
  secantDominatesAll sigPts (upperHullSegs sigPts) &&
  secantDominatesAll topPts (upperHullSegs topPts) &&
  secantDominatesAll lowPts (upperHullSegs lowPts)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem hulls_part1 : (List.range 12).all (fun i => checkHullForR (i + 1)) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem hulls_part2 : (List.range 6).all (fun i => checkHullForR (i + 13)) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem hulls_part3 : (List.range 3).all (fun i => checkHullForR (i + 19)) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem hulls_part4 : (List.range 2).all (fun i => checkHullForR (i + 22)) = true := by decide

theorem all_hulls_r1_23_verified :
    (List.range 23).all (fun i => checkHullForR (i + 1)) = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  by_cases h12 : i < 12
  · exact (List.all_eq_true.mp hulls_part1) i (List.mem_range.mpr h12)
  · by_cases h18 : i < 18
    · have h := (List.all_eq_true.mp hulls_part2) (i - 12) (List.mem_range.mpr (by omega))
      rwa [show (i - 12) + 13 = i + 1 from by omega] at h
    · by_cases h21 : i < 21
      · have h := (List.all_eq_true.mp hulls_part3) (i - 18) (List.mem_range.mpr (by omega))
        rwa [show (i - 18) + 19 = i + 1 from by omega] at h
      · have h := (List.all_eq_true.mp hulls_part4) (i - 21) (List.mem_range.mpr (by omega))
        rwa [show (i - 21) + 22 = i + 1 from by omega] at h

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem sigmaH3IcUbFast_eq_2_all :
    (List.range 23).all (fun r0 =>
      let r := r0 + 1
      let ub := 1 + r + (r * (r - 1)) / 2
      (List.range (ub + 1)).all (fun z => sigmaH3IcUbFast r z == sigmaH3IcUb2 r z)) = true := by
  decide

theorem sigmaH3IcUbFast_eq_sigmaH3IcUb (r z : Nat)
    (hr1 : 1 ≤ r) (hr23 : r ≤ 23) (hz : z ≤ 1 + r + (r * (r - 1)) / 2) :
    sigmaH3IcUbFast r z = sigmaH3IcUb r z := by
  have hr := (List.all_eq_true.mp sigmaH3IcUbFast_eq_2_all) (r - 1) (List.mem_range.mpr (by omega))
  dsimp only at hr
  rw [show (r - 1) + 1 = r from by omega] at hr
  have hz' := (List.all_eq_true.mp hr) z (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at hz'
  rw [hz', sigmaH3IcUb_eq_2]

def checkTopUbEqRange (rStart count : Nat) : Bool :=
  (List.range count).all (fun r0 =>
    let r := r0 + rStart
    let ub := 1 + r + (r * (r - 1)) / 2
    (List.range (ub + 1)).all (fun z => sigmaTopFiberUbFast r z == sigmaTopFiberUb r z))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem sigmaTopFiberUbFast_eq_part1 : checkTopUbEqRange 1 15 = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem sigmaTopFiberUbFast_eq_part2 : checkTopUbEqRange 16 4 = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem sigmaTopFiberUbFast_eq_part3 : checkTopUbEqRange 20 2 = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem sigmaTopFiberUbFast_eq_part4 : checkTopUbEqRange 22 2 = true := by decide

theorem sigmaTopFiberUbFast_eq_sigmaTopFiberUb (r z : Nat)
    (hr1 : 1 ≤ r) (_hr23 : r ≤ 23) (hz : z ≤ 1 + r + (r * (r - 1)) / 2) :
    sigmaTopFiberUbFast r z = sigmaTopFiberUb r z := by
  have pick : ∀ rs c, checkTopUbEqRange rs c = true → rs ≤ r → r < rs + c →
      sigmaTopFiberUbFast r z = sigmaTopFiberUb r z := by
    intro rs c hchk hrs hlt
    have hr := (List.all_eq_true.mp hchk) (r - rs) (List.mem_range.mpr (by omega))
    dsimp only at hr
    rw [show (r - rs) + rs = r from by omega] at hr
    have hz' := (List.all_eq_true.mp hr) z (List.mem_range.mpr (by omega))
    exact beq_iff_eq.mp hz'
  by_cases h15 : r ≤ 15
  · exact pick 1 15 sigmaTopFiberUbFast_eq_part1 hr1 (by omega)
  · by_cases h19 : r ≤ 19
    · exact pick 16 4 sigmaTopFiberUbFast_eq_part2 (by omega) (by omega)
    · by_cases h21 : r ≤ 21
      · exact pick 20 2 sigmaTopFiberUbFast_eq_part3 (by omega) (by omega)
      · exact pick 22 2 sigmaTopFiberUbFast_eq_part4 (by omega) (by omega)

def checkShardEntry (mode : P4Orbit) (entry : Nat × CertTree) : Bool :=
  let nv := match mode with | .K_eq_3 => 32 | _ => 44
  let bt := buildRowTrie (buildShardRows entry.1 mode)
  checkTree (entry.1 - 3) nv bt.1 bt.2 entry.2

theorem listAllTakeDrop {α : Type} (L : List α) (k : Nat) (p : α → Bool)
    (ht : (L.take k).all p = true) (hd : (L.drop k).all p = true) : L.all p = true := by
  rw [← List.take_append_drop k L, List.all_append]
  simp [ht, hd]

theorem listAllSplit5 {α : Type} (L : List α) (k1 k2 k3 k4 : Nat) (p : α → Bool) :
    (L.take k1).all p = true →
    ((L.drop k1).take k2).all p = true →
    (((L.drop k1).drop k2).take k3).all p = true →
    ((((L.drop k1).drop k2).drop k3).take k4).all p = true →
    ((((L.drop k1).drop k2).drop k3).drop k4).all p = true →
    L.all p = true := by
  intro h1 h2 h3 h4 h5
  have hd3 := listAllTakeDrop _ k4 p h4 h5
  have hd2 := listAllTakeDrop _ k3 p h3 hd3
  have hd1 := listAllTakeDrop _ k2 p h2 hd2
  exact listAllTakeDrop L k1 p h1 hd1

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k3_part1 : (k3Certs.take 7).all (checkShardEntry .K_eq_3) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k3_part2 : ((k3Certs.drop 7).take 5).all (checkShardEntry .K_eq_3) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k3_part3 : (((k3Certs.drop 7).drop 5).take 4).all (checkShardEntry .K_eq_3) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k3_part4 : ((((k3Certs.drop 7).drop 5).drop 4).take 3).all (checkShardEntry .K_eq_3) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k3_part5 : ((((k3Certs.drop 7).drop 5).drop 4).drop 3).all (checkShardEntry .K_eq_3) = true := by decide

theorem pillar4_k3_all_22_verified : k3Certs.all (checkShardEntry .K_eq_3) = true :=
  listAllSplit5 k3Certs 7 5 4 3 (checkShardEntry .K_eq_3)
    pillar4_k3_part1 pillar4_k3_part2 pillar4_k3_part3 pillar4_k3_part4 pillar4_k3_part5

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4star_part1 : (k4StarCerts.take 7).all (checkShardEntry .K4_Star) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4star_part2 : ((k4StarCerts.drop 7).take 5).all (checkShardEntry .K4_Star) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4star_part3 : (((k4StarCerts.drop 7).drop 5).take 5).all (checkShardEntry .K4_Star) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4star_part4 : ((((k4StarCerts.drop 7).drop 5).drop 5).take 3).all (checkShardEntry .K4_Star) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4star_part5 : ((((k4StarCerts.drop 7).drop 5).drop 5).drop 3).all (checkShardEntry .K4_Star) = true := by decide

theorem pillar4_k4_star_all_23_verified : k4StarCerts.all (checkShardEntry .K4_Star) = true :=
  listAllSplit5 k4StarCerts 7 5 5 3 (checkShardEntry .K4_Star)
    pillar4_k4star_part1 pillar4_k4star_part2 pillar4_k4star_part3 pillar4_k4star_part4 pillar4_k4star_part5

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4tri_part1 : (k4TriCerts.take 7).all (checkShardEntry .K4_Triangle) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4tri_part2 : ((k4TriCerts.drop 7).take 5).all (checkShardEntry .K4_Triangle) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4tri_part3 : (((k4TriCerts.drop 7).drop 5).take 5).all (checkShardEntry .K4_Triangle) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4tri_part4 : ((((k4TriCerts.drop 7).drop 5).drop 5).take 3).all (checkShardEntry .K4_Triangle) = true := by decide

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem pillar4_k4tri_part5 : ((((k4TriCerts.drop 7).drop 5).drop 5).drop 3).all (checkShardEntry .K4_Triangle) = true := by decide

theorem pillar4_k4_tri_all_23_verified : k4TriCerts.all (checkShardEntry .K4_Triangle) = true :=
  listAllSplit5 k4TriCerts 7 5 5 3 (checkShardEntry .K4_Triangle)
    pillar4_k4tri_part1 pillar4_k4tri_part2 pillar4_k4tri_part3 pillar4_k4tri_part4 pillar4_k4tri_part5

theorem pillar4_shard_ranges_complete :
    k3Certs.map Prod.fst = List.range' 5 22 ∧
    k4StarCerts.map Prod.fst = List.range' 5 23 ∧
    k4TriCerts.map Prod.fst = List.range' 5 23 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Theorem 6.1 (Complete Pillar 4 Finite Closure across ALL 68 shards in the Lean 4 kernel). -/
theorem thm_pillar4_all_68_shards_unsat
    (mode : P4Orbit) (n : Nat) (xs : List Int)
    (hbounds : (mode = .K_eq_3 ∧ 5 ≤ n ∧ n ≤ 26) ∨
               (mode = .K4_Star ∧ 5 ≤ n ∧ n ≤ 27) ∨
               (mode = .K4_Triangle ∧ 5 ≤ n ∧ n ≤ 27))
    (hxlen : xs.length = match mode with | .K_eq_3 => 32 | _ => 44)
    (hsat : RowsSat (buildShardRows n mode) xs)
    (hprod : mode = .K_eq_3 →
      xs.getD 4 0 ≥ 1 ∧ xs.getD 6 0 ≥ 1 ∧ (xs.getD 4 0 - 1) * (xs.getD 6 0 - 1) ≥ Int.ofNat (n - 3)) :
    False := by
  have hmem_of_range : ∀ (L : List (Nat × CertTree)) (k len m : Nat),
      L.map Prod.fst = List.range' k len → k ≤ m → m < k + len → ∃ t, (m, t) ∈ L := by
    intro L k len m hmap hk hlt
    have hm : m ∈ List.range' k len := List.mem_range'.mpr ⟨m - k, by omega, by omega⟩
    rw [← hmap, List.mem_map] at hm
    rcases hm with ⟨⟨m', t⟩, hmemL, hm_eq⟩
    dsimp only at hm_eq
    subst hm_eq
    exact ⟨t, hmemL⟩
  rcases hbounds with ⟨rfl, hn5, hn26⟩ | ⟨rfl, hn5, hn27⟩ | ⟨rfl, hn5, hn27⟩
  · obtain ⟨t, ht⟩ := hmem_of_range k3Certs 5 22 n pillar4_shard_ranges_complete.1 hn5 (by omega)
    have hchk := (List.all_eq_true.mp pillar4_k3_all_22_verified) (n, t) ht
    dsimp only [checkShardEntry] at hchk
    exact checkTree_sound (n - 3) t 32 _ _ xs hxlen (buildRowTrie_sat _ xs hsat) (fun _ => hprod rfl) hchk
  · obtain ⟨t, ht⟩ := hmem_of_range k4StarCerts 5 23 n pillar4_shard_ranges_complete.2.1 hn5 (by omega)
    have hchk := (List.all_eq_true.mp pillar4_k4_star_all_23_verified) (n, t) ht
    dsimp only [checkShardEntry] at hchk
    exact checkTree_sound (n - 3) t 44 _ _ xs hxlen (buildRowTrie_sat _ xs hsat) (fun h => by cases h) hchk
  · obtain ⟨t, ht⟩ := hmem_of_range k4TriCerts 5 23 n pillar4_shard_ranges_complete.2.2 hn5 (by omega)
    have hchk := (List.all_eq_true.mp pillar4_k4_tri_all_23_verified) (n, t) ht
    dsimp only [checkShardEntry] at hchk
    exact checkTree_sound (n - 3) t 44 _ _ xs hxlen (buildRowTrie_sat _ xs hsat) (fun h => by cases h) hchk

end FranklHeight5
