import FranklHeight5.Pillar4Rows

/-!
# Pillar 4 Bridge: Closing All Minimal Height-5 Counterexamples

Constructs the canonical 32- or 44-variable witness vector `canonical_witness_vec w`
for any `w : CanonicalP4Witness`, proves `RowsSat (buildShardRows w.n w.mode) (canonical_witness_vec w)`
(along with `prod35` when `w.mode = .K_eq_3`), and combines `exists_canonical_p4_family` with
`thm_pillar4_all_68_shards_unsat` to prove `thm_no_minimal_height5_counterexample`.
-/

namespace FranklHeight5

/-! ## Witness Vector & Index Lookup Helpers -/

def canonical_witness_vec (w : CanonicalP4Witness) : List Int :=
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  let zf := fun p => Int.ofNat (fiberTrace w.F' K p).length
  let sig := fun p => Int.ofNat (avoidSum R (fiberTrace w.F' K p))
  let c2 := fun p => Int.ofNat (c2Count (barFamily R (fiberTrace w.F' K p)) R)
  match w.mode with
  | .K_eq_3 =>
    [Int.ofNat w.t] ++
    (List.range 8).map zf ++
    (List.range 8).map sig ++
    ([1, 2, 3, 4, 5, 6, 7] : List Nat).map c2 ++
    (List.range 8).map (fun idx => Int.ofNat (vennBucket w idx))
  | _ =>
    [Int.ofNat w.t] ++
    (List.range 16).map zf ++
    (List.range 16).map sig ++
    ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] : List Nat).map c2

private theorem getD_append_left {α : Type} (L1 L2 : List α) (i : Nat) (d : α)
    (hi : i < L1.length) :
    (L1 ++ L2).getD i d = L1.getD i d := by
  induction L1 generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ k => simp only [List.length_cons] at hi; exact ih k (by omega)

private theorem getD_append_right {α : Type} (L1 L2 : List α) (i : Nat) (d : α)
    (hi : L1.length ≤ i) :
    (L1 ++ L2).getD i d = L2.getD (i - L1.length) d := by
  induction L1 generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.length_cons] at hi ⊢
      simpa [Nat.succ_sub_succ_eq_sub] using ih k (by omega)

private theorem getD_mem_of_lt {α : Type} {L : List α} {i : Nat} (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ k => simp only [List.length_cons] at hi; exact List.mem_cons_of_mem _ (ih (by omega))

private theorem getD_map_range {α : Type} (m : Nat) (f : Nat → α) (i : Nat) (d : α)
    (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  simp [List.getD, hi]

private theorem c2_k3_spec (f : Nat → Int) (p : Nat)
    (hp : p ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat)) :
    17 ≤ c2Idx3 p ∧ c2Idx3 p < 24 ∧
    (([1, 2, 3, 4, 5, 6, 7] : List Nat).map f).getD (c2Idx3 p - 17) 0 = f p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl⟩

private theorem c2_k4_spec (f : Nat → Int) (p : Nat)
    (hp : p ∈ ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] : List Nat)) :
    33 ≤ c2Idx4 p ∧ c2Idx4 p < 44 ∧
    (([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] : List Nat).map f).getD (c2Idx4 p - 33) 0 = f p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, rfl⟩

theorem canonical_witness_vec_length (w : CanonicalP4Witness) :
    (canonical_witness_vec w).length = match w.mode with | .K_eq_3 => 32 | _ => 44 := by
  unfold canonical_witness_vec
  cases w.mode <;> simp [List.length_append]

private theorem vec_getD_0 (w : CanonicalP4Witness) :
    (canonical_witness_vec w).getD 0 0 = Int.ofNat w.t := by
  unfold canonical_witness_vec
  dsimp only
  cases w.mode <;> simp only [List.append_assoc] <;> rfl

private theorem vec_getD_zf (w : CanonicalP4Witness) (p : Nat)
    (hp : p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) :
    (canonical_witness_vec w).getD (1 + p) 0 =
      Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) p).length := by
  unfold canonical_witness_vec
  dsimp only
  cases hm : w.mode <;> simp only [hm] at hp ⊢
  · have hp8 : p < 8 := by simpa using hp
    simp only [List.append_assoc]
    rw [getD_append_right ([Int.ofNat w.t]) _ (1 + p) 0 (by simp), List.length_singleton,
      show 1 + p - 1 = p from by omega]
    rw [getD_append_left _ _ _ _ (by simp [hp8]), getD_map_range 8 _ p 0 hp8]
  · have hp16 : p < 16 := by simpa using hp
    simp only [List.append_assoc]
    rw [getD_append_right ([Int.ofNat w.t]) _ (1 + p) 0 (by simp), List.length_singleton,
      show 1 + p - 1 = p from by omega]
    rw [getD_append_left _ _ _ _ (by simp [hp16]), getD_map_range 16 _ p 0 hp16]
  · have hp16 : p < 16 := by simpa using hp
    simp only [List.append_assoc]
    rw [getD_append_right ([Int.ofNat w.t]) _ (1 + p) 0 (by simp), List.length_singleton,
      show 1 + p - 1 = p from by omega]
    rw [getD_append_left _ _ _ _ (by simp [hp16]), getD_map_range 16 _ p 0 hp16]

private theorem vec_getD_sig (w : CanonicalP4Witness) (p : Nat)
    (hp : p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) :
    (canonical_witness_vec w).getD (1 + (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) + p) 0 =
      Int.ofNat (avoidSum (sdiffMask (unionAll w.F') (critMask w.F' w.t))
        (fiberTrace w.F' (critMask w.F' w.t) p)) := by
  unfold canonical_witness_vec
  dsimp only
  cases hm : w.mode <;> simp only [hm] at hp ⊢
  · have hp8 : p < 8 := by simpa using hp
    simp only [List.append_assoc]
    rw [show 1 + (1 <<< 3) + p = 9 + p from by omega]
    rw [getD_append_right ([Int.ofNat w.t]) _ (9 + p) 0 (by simp; omega), List.length_singleton]
    rw [getD_append_right ((List.range 8).map _) _ (9 + p - 1) 0 (by simp),
      List.length_map, List.length_range, show 9 + p - 1 - 8 = p from by omega]
    rw [getD_append_left _ _ _ _ (by simp [hp8]), getD_map_range 8 _ p 0 hp8]
  · have hp16 : p < 16 := by simpa using hp
    simp only [List.append_assoc]
    rw [show 1 + (1 <<< 4) + p = 17 + p from by omega]
    rw [getD_append_right ([Int.ofNat w.t]) _ (17 + p) 0 (by simp; omega), List.length_singleton]
    rw [getD_append_right ((List.range 16).map _) _ (17 + p - 1) 0 (by simp),
      List.length_map, List.length_range, show 17 + p - 1 - 16 = p from by omega]
    rw [getD_append_left _ _ _ _ (by simp [hp16]), getD_map_range 16 _ p 0 hp16]
  · have hp16 : p < 16 := by simpa using hp
    simp only [List.append_assoc]
    rw [show 1 + (1 <<< 4) + p = 17 + p from by omega]
    rw [getD_append_right ([Int.ofNat w.t]) _ (17 + p) 0 (by simp; omega), List.length_singleton]
    rw [getD_append_right ((List.range 16).map _) _ (17 + p - 1) 0 (by simp),
      List.length_map, List.length_range, show 17 + p - 1 - 16 = p from by omega]
    rw [getD_append_left _ _ _ _ (by simp [hp16]), getD_map_range 16 _ p 0 hp16]

private theorem vec_getD_c2_k3 (w : CanonicalP4Witness) (hm : w.mode = .K_eq_3) (p : Nat)
    (hp : p ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat)) :
    c2Idx3 p < (canonical_witness_vec w).length ∧
    (canonical_witness_vec w).getD (c2Idx3 p) 0 =
      Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
        (fiberTrace w.F' (critMask w.F' w.t) p))
        (sdiffMask (unionAll w.F') (critMask w.F' w.t))) := by
  have hlen := canonical_witness_vec_length w
  have hs := c2_k3_spec (fun q => Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
    (fiberTrace w.F' (critMask w.F' w.t) q)) (sdiffMask (unionAll w.F') (critMask w.F' w.t)))) p hp
  have hs1 := hs.1
  have hs2 := hs.2.1
  refine ⟨by rw [hlen, hm]; dsimp only; omega, ?_⟩
  unfold canonical_witness_vec
  dsimp only
  simp only [hm, List.append_assoc]
  rw [getD_append_right ([Int.ofNat w.t]) _ (c2Idx3 p) 0 (by simp; omega), List.length_singleton]
  rw [getD_append_right ((List.range 8).map _) _ (c2Idx3 p - 1) 0 (by simp; omega),
    List.length_map, List.length_range]
  rw [getD_append_right ((List.range 8).map _) _ (c2Idx3 p - 1 - 8) 0 (by simp; omega),
    List.length_map, List.length_range]
  rw [getD_append_left _ _ _ _ (by simp; omega)]
  rw [show c2Idx3 p - 1 - 8 - 8 = c2Idx3 p - 17 from by omega]
  exact hs.2.2

private theorem vec_getD_v_k3 (w : CanonicalP4Witness) (hm : w.mode = .K_eq_3) (idx : Nat)
    (hidx : idx < 8) :
    (canonical_witness_vec w).getD (24 + idx) 0 = Int.ofNat (vennBucket w idx) := by
  unfold canonical_witness_vec
  dsimp only
  simp only [hm, List.append_assoc]
  rw [getD_append_right ([Int.ofNat w.t]) _ (24 + idx) 0 (by simp; omega), List.length_singleton]
  rw [getD_append_right ((List.range 8).map _) _ (24 + idx - 1) 0 (by simp; omega),
    List.length_map, List.length_range]
  rw [getD_append_right ((List.range 8).map _) _ (24 + idx - 1 - 8) 0 (by simp; omega),
    List.length_map, List.length_range]
  rw [getD_append_right (([1, 2, 3, 4, 5, 6, 7] : List Nat).map _) _ (24 + idx - 1 - 8 - 8) 0
    (by simp; omega)]
  simp only [List.length_map, List.length_cons, List.length_nil]
  rw [show 24 + idx - 1 - 8 - 8 - (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) = idx from by omega]
  exact getD_map_range 8 (fun i => Int.ofNat (vennBucket w i)) idx 0 hidx

private theorem vec_getD_c2_k4 (w : CanonicalP4Witness) (hm : w.mode ≠ .K_eq_3) (p : Nat)
    (hp : p ∈ ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] : List Nat)) :
    c2Idx4 p < (canonical_witness_vec w).length ∧
    (canonical_witness_vec w).getD (c2Idx4 p) 0 =
      Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
        (fiberTrace w.F' (critMask w.F' w.t) p))
        (sdiffMask (unionAll w.F') (critMask w.F' w.t))) := by
  have hlen := canonical_witness_vec_length w
  have hs := c2_k4_spec (fun q => Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
    (fiberTrace w.F' (critMask w.F' w.t) q)) (sdiffMask (unionAll w.F') (critMask w.F' w.t)))) p hp
  refine ⟨by cases hw : w.mode <;> simp [hw] at hm hlen <;> omega, ?_⟩
  unfold canonical_witness_vec
  dsimp only
  cases hw : w.mode
  · exact False.elim (hm hw)
  all_goals
    simp only [List.append_assoc]
    rw [getD_append_right ([Int.ofNat w.t]) _ (c2Idx4 p) 0 (by simp; omega), List.length_singleton]
    rw [getD_append_right ((List.range 16).map _) _ (c2Idx4 p - 1) 0 (by simp; omega),
      List.length_map, List.length_range]
    rw [getD_append_right ((List.range 16).map _) _ (c2Idx4 p - 1 - 16) 0 (by simp; omega),
      List.length_map, List.length_range]
    rw [show c2Idx4 p - 1 - 16 - 16 = c2Idx4 p - 33 from by omega]
    exact hs.2.2

/-! ## Row Satisfaction Helpers -/

private theorem rowsSat_append {L1 L2 : List SparseRow} {xs : List Int}
    (h1 : RowsSat L1 xs) (h2 : RowsSat L2 xs) : RowsSat (L1 ++ L2) xs := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

private theorem rowsSat_map {α : Type} {L : List α} {f : α → SparseRow} {xs : List Int}
    (h : ∀ a ∈ L, RowSat (f a) xs) : RowsSat (L.map f) xs := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨a, ha, rfl⟩
  exact h a ha

private theorem rowsSat_flatMap {α : Type} {L : List α} {f : α → List SparseRow} {xs : List Int}
    (h : ∀ a ∈ L, RowsSat (f a) xs) : RowsSat (L.flatMap f) xs := by
  intro r hr
  rcases List.mem_flatMap.mp hr with ⟨a, ha, hfa⟩
  exact h a ha r hfa

private theorem evalSparse_append (p1 p2 : List (Nat × Int)) (xs : List Int) :
    evalSparse (p1 ++ p2) xs = evalSparse p1 xs + evalSparse p2 xs := by
  induction p1 with
  | nil => simp [evalSparse]
  | cons a t ih =>
    rcases a with ⟨j, c⟩
    simp only [List.cons_append, evalSparse, ih]
    omega

private theorem evalSparse_neg (pairs : List (Nat × Int)) (xs : List Int) :
    evalSparse (pairs.map (fun (k, v) => (k, -v))) xs = -evalSparse pairs xs := by
  induction pairs with
  | nil => simp [evalSparse]
  | cons a t ih =>
    rcases a with ⟨k, v⟩
    simp only [List.map_cons, evalSparse, ih]
    grind

private theorem evalSparse_map_coeff {α : Type} (L : List α) (idx : α → Nat) (c : Int)
    (xs : List Int) :
    evalSparse (L.map (fun a => (idx a, c))) xs = c * (L.map (fun a => xs.getD (idx a) 0)).sum := by
  induction L with
  | nil => simp [evalSparse]
  | cons a t ih =>
    simp only [List.map_cons, evalSparse, List.sum_cons, ih]
    grind

private theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ofNat_add, ih, show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, Int.add_mul,
      Int.one_mul]

private theorem sum_map_ofNat {α : Type} (L : List α) (f : α → Nat) :
    (L.map (fun a => Int.ofNat (f a))).sum = Int.ofNat (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, ofNat_add]

private theorem evalSparse_map_coeff_congr {α : Type} (L : List α) (idx : α → Nat) (c : Int)
    (xs : List Int) (g : α → Nat) (hg : ∀ a ∈ L, xs.getD (idx a) 0 = Int.ofNat (g a)) :
    evalSparse (L.map (fun a => (idx a, c))) xs = c * Int.ofNat (L.map g).sum := by
  rw [evalSparse_map_coeff, List.map_congr_left hg, sum_map_ofNat]

private theorem rowLe_sat (pairs : List (Nat × Int)) (rhs : Int) (xs : List Int)
    (hidx : ∀ p ∈ pairs, p.1 < xs.length) (hle : evalSparse pairs xs ≤ rhs) :
    RowSat (rowLe pairs rhs) xs :=
  ⟨hidx, hle⟩

private theorem rowGe_sat (pairs : List (Nat × Int)) (rhs : Int) (xs : List Int)
    (hidx : ∀ p ∈ pairs, p.1 < xs.length) (hge : rhs ≤ evalSparse pairs xs) :
    RowSat (rowGe pairs rhs) xs := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases List.mem_map.mp hp with ⟨⟨k, v⟩, hkv, rfl⟩
    exact hidx (k, v) hkv
  · simp only [rowGe, evalSparse_neg]
    omega

private theorem rowsEq_sat (pairs : List (Nat × Int)) (rhs : Int) (xs : List Int)
    (hidx : ∀ p ∈ pairs, p.1 < xs.length) (heq : evalSparse pairs xs = rhs) :
    RowsSat (rowsEq pairs rhs) xs := by
  intro r hr
  simp only [rowsEq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact rowLe_sat pairs rhs xs hidx (Int.le_of_eq heq)
  · exact rowGe_sat pairs rhs xs hidx (Int.le_of_eq heq.symm)

/-! ## Main Row-Satisfaction Theorem & Extinction -/

theorem canonical_rows_sat (w : CanonicalP4Witness) :
    RowsSat (buildShardRows w.n w.mode) (canonical_witness_vec w) := by
  let K := critMask w.F' w.t
  let R := sdiffMask (unionAll w.F') K
  let zf := fun p => (fiberTrace w.F' K p).length
  let sig := fun p => avoidSum R (fiberTrace w.F' K p)
  let c2 := fun p => c2Count (barFamily R (fiberTrace w.F' K p)) R
  let xs := canonical_witness_vec w
  have hxlen := canonical_witness_vec_length w
  have hxs_pos : 0 < xs.length := by
    dsimp only [xs]; rw [hxlen]; cases w.mode <;> decide
  have hzf_len : ∀ p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4), 1 + p < xs.length := by
    intro p hp; dsimp only [xs]; rw [hxlen]
    cases hm : w.mode <;> simp [hm] at hp ⊢ <;> omega
  have hsig_len : ∀ p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4),
      1 + (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) + p < xs.length := by
    intro p hp; dsimp only [xs]; rw [hxlen]
    cases hm : w.mode <;> simp [hm] at hp ⊢ <;> omega
  have hget0 : xs.getD 0 0 = Int.ofNat w.t := vec_getD_0 w
  have hgetZ : ∀ p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4),
      xs.getD (1 + p) 0 = Int.ofNat (zf p) := fun p hp => vec_getD_zf w p hp
  have hgetS : ∀ p < 1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4),
      xs.getD (1 + (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) + p) 0 = Int.ofNat (sig p) :=
    fun p hp => vec_getD_sig w p hp
  have ht := lem_p4_t_bounds w
  have hfb := lem_p4_fiber_bounds w
  have hbal := lem_p4_balance w
  have hcuts := lem_p4_fiber_cuts w
  dsimp only at ht hfb hbal hcuts
  dsimp only [K, R, zf, sig, c2] at hgetZ hgetS
  change RowsSat (buildShardRows w.n w.mode) xs
  dsimp only [buildShardRows]
  refine rowsSat_append (rowsSat_append (rowsSat_append (rowsSat_append (rowsSat_append (rowsSat_append
    ?_ ?_) ?_) ?_) ?_) ?_) ?_
  -- 1. r0
  · intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl
    · exact rowGe_sat [(0, 1)] (Int.ofNat (2 * w.n - 1)) xs
        (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hxs_pos)
        (by simp only [evalSparse, hget0, Int.one_mul, Int.add_zero]; exact Int.ofNat_le.mpr ht.1)
    · exact rowLe_sat [(0, 1)] (exactFtTCeiling w.n w.mode) xs
        (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hxs_pos)
        (by simp only [evalSparse, hget0, Int.one_mul, Int.add_zero]; exact ht.2)
  -- 2. r1
  · cases hm : w.mode
    · simp only [hm] at hfb hzf_len hgetZ ⊢
      have hz0 := hfb.1
      have hzMid := hfb.2.1
      have hz7 := hfb.2.2
      refine rowsSat_append (rowsSat_append ?_ ?_) ?_
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        have h0_lt : 1 + 0 < xs.length := hzf_len 0 (by decide)
        have h0_val := hgetZ 0 (by decide)
        rcases hrow with rfl | rfl
        · exact rowGe_sat [(1 + 0, 1)] 0 xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h0_lt)
            (by simp only [evalSparse, h0_val, Int.one_mul, Int.add_zero]
                simp only [Int.ofNat_eq_natCast]; omega)
        · refine rowLe_sat [(1 + 0, 1)] _ xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h0_lt) ?_
          simp only [evalSparse, h0_val, Int.one_mul, Int.add_zero]
          split <;> rename_i hr2
          · simp only [hr2, ↓reduceIte] at hz0
            simp only [Int.ofNat_eq_natCast] at hz0 ⊢; omega
          · have hneq : (w.n - 3 == 2) = false := by cases h : (w.n - 3 == 2) <;> simp_all
            simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hz0
            exact Int.ofNat_le.mpr hz0
      · apply rowsSat_flatMap; intro i hi
        rw [List.mem_range] at hi
        have hp_lt : i + 1 < 1 <<< 3 := by omega
        have h16 := hzMid (i + 1) (by omega) (by omega)
        intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · exact rowGe_sat [(1 + (i + 1), 1)] 1 xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hzf_len _ hp_lt)
            (by simp only [evalSparse, hgetZ _ hp_lt, Int.one_mul, Int.add_zero]
                exact Int.ofNat_le.mpr h16.1)
        · exact rowLe_sat [(1 + (i + 1), 1)] _ xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hzf_len _ hp_lt)
            (by simp only [evalSparse, hgetZ _ hp_lt, Int.one_mul, Int.add_zero]
                exact Int.ofNat_le.mpr h16.2)
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        have hp_lt : 7 < 1 <<< 3 := by decide
        rcases hrow with rfl | rfl
        · exact rowGe_sat [(1 + 7, 1)] (Int.ofNat (w.n - 3) + 1) xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hzf_len 7 hp_lt)
            (by simp only [evalSparse, hgetZ 7 hp_lt, Int.one_mul, Int.add_zero]
                simp only [Int.ofNat_eq_natCast] at hz7 ⊢; omega)
        · exact rowLe_sat [(1 + 7, 1)] _ xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hzf_len 7 hp_lt)
            (by simp only [evalSparse, hgetZ 7 hp_lt, Int.one_mul, Int.add_zero]
                exact Int.ofNat_le.mpr hz7.2)
    all_goals
      simp only [hm] at hfb hzf_len hgetZ ⊢
      have hz0 := hfb.1
      have hzAll := hfb.2
      apply rowsSat_append
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        have h0_lt : 1 + 0 < xs.length := hzf_len 0 (by decide)
        have h0_val := hgetZ 0 (by decide)
        rcases hrow with rfl | rfl
        · exact rowGe_sat [(1 + 0, 1)] 0 xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h0_lt)
            (by simp only [evalSparse, h0_val, Int.one_mul, Int.add_zero]
                simp only [Int.ofNat_eq_natCast]; omega)
        · exact rowLe_sat [(1 + 0, 1)] 1 xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h0_lt)
            (by simp only [evalSparse, h0_val, Int.one_mul, Int.add_zero]
                simp only [Int.ofNat_eq_natCast] at hz0 ⊢; omega)
      · apply rowsSat_flatMap; intro i hi
        rw [List.mem_range] at hi
        have hp_lt : i + 1 < 1 <<< 4 := by omega
        have hpc_b : (List.range 15).all (fun k => let pc := pop4 (k + 1); 1 ≤ pc && pc ≤ 4) = true := by
          decide
        have hpc := (List.all_eq_true.mp hpc_b) i (List.mem_range.mpr hi)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
        have hfbp := hzAll (i + 1) (by omega) (by omega)
        have h_lt := hzf_len (i + 1) hp_lt
        have h_val := hgetZ (i + 1) hp_lt
        by_cases hpc1 : pop4 (i + 1) = 1
        · simp only [hpc1, beq_self_eq_true, ↓reduceIte]
          have hle := hfbp.1 hpc1
          intro row hrow
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
          rcases hrow with rfl | rfl
          · exact rowGe_sat [(1 + (i + 1), 1)] 0 xs
              (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h_lt)
              (by simp only [evalSparse, h_val, Int.one_mul, Int.add_zero]
                  simp only [Int.ofNat_eq_natCast]; omega)
          · exact rowLe_sat [(1 + (i + 1), 1)] _ xs
              (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h_lt)
              (by simp only [evalSparse, h_val, Int.one_mul, Int.add_zero]
                  simp only [Int.ofNat_eq_natCast] at hle ⊢; omega)
        · have hne1 : (pop4 (i + 1) == 1) = false := beq_false_of_ne hpc1
          simp only [hne1, Bool.false_eq_true, ↓reduceIte]
          by_cases hpc23 : pop4 (i + 1) = 2 ∨ pop4 (i + 1) = 3
          · have hcond : (pop4 (i + 1) == 2 || pop4 (i + 1) == 3) = true := by
              rcases hpc23 with h2 | h3
              · rw [h2]; rfl
              · rw [h3]; rfl
            simp only [hcond, ↓reduceIte]
            have h23 := hfbp.2.1 hpc23
            intro row hrow
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
            rcases hrow with rfl | rfl
            · exact rowGe_sat [(1 + (i + 1), 1)] 1 xs
                (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h_lt)
                (by simp only [evalSparse, h_val, Int.one_mul, Int.add_zero]
                    simp only [Int.ofNat_eq_natCast]; omega)
            · exact rowLe_sat [(1 + (i + 1), 1)] _ xs
                (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h_lt)
                (by simp only [evalSparse, h_val, Int.one_mul, Int.add_zero]
                    exact Int.ofNat_le.mpr h23.2)
          · have hfalse : (pop4 (i + 1) == 2 || pop4 (i + 1) == 3) = false := by
              cases h2 : (pop4 (i + 1) == 2) <;> cases h3 : (pop4 (i + 1) == 3)
              · rfl
              · exact False.elim (hpc23 (Or.inr (beq_iff_eq.mp h3)))
              · exact False.elim (hpc23 (Or.inl (beq_iff_eq.mp h2)))
              · exact False.elim (hpc23 (Or.inl (beq_iff_eq.mp h2)))
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            have hpc4 : pop4 (i + 1) = 4 := by
              rcases (by omega : pop4 (i + 1) = 1 ∨ pop4 (i + 1) = 2 ∨ pop4 (i + 1) = 3 ∨
                pop4 (i + 1) = 4) with h | h | h | h
              · exact False.elim (hpc1 h)
              · exact False.elim (hpc23 (Or.inl h))
              · exact False.elim (hpc23 (Or.inr h))
              · exact h
            have h4 := hfbp.2.2 hpc4
            intro row hrow
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
            rcases hrow with rfl | rfl
            · exact rowGe_sat [(1 + (i + 1), 1)] (Int.ofNat (w.n - 4) + 1) xs
                (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h_lt)
                (by simp only [evalSparse, h_val, Int.one_mul, Int.add_zero]
                    simp only [Int.ofNat_eq_natCast] at h4 ⊢; omega)
            · exact rowLe_sat [(1 + (i + 1), 1)] _ xs
                (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact h_lt)
                (by simp only [evalSparse, h_val, Int.one_mul, Int.add_zero]
                    exact Int.ofNat_le.mpr h4.2)
  -- 3. rBalSum
  · cases hm : w.mode <;>
    · simp only [hm] at hzf_len hgetZ hbal ⊢
      apply rowsEq_sat
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          exact hzf_len p (List.mem_range.mp hp)
        · simp only [List.mem_singleton] at hq; rw [hq]; exact hxs_pos
      · rw [evalSparse_append, evalSparse_map_coeff_congr _ (fun p => 1 + p) 1 xs
            (fun p => (fiberTrace w.F' (critMask w.F' w.t) p).length)
            (fun p hp => hgetZ p (List.mem_range.mp hp))]
        rw [hbal.1]
        simp only [evalSparse, hget0, Int.one_mul, Int.add_zero]
        simp only [Int.ofNat_eq_natCast]; omega
  -- 4. rBalBits
  · cases hm : w.mode <;>
    · simp only [hm] at hzf_len hgetZ hbal ⊢
      apply rowsSat_flatMap; intro bit hbit
      rw [List.mem_range] at hbit
      apply rowsEq_sat
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          exact hzf_len p (List.mem_range.mp (List.mem_filter.mp hp).1)
        · simp only [List.mem_singleton] at hq; rw [hq]; exact hxs_pos
      · rw [evalSparse_append, evalSparse_map_coeff_congr _ (fun p => 1 + p) 1 xs
            (fun p => (fiberTrace w.F' (critMask w.F' w.t) p).length)
            (fun p hp => hgetZ p (List.mem_range.mp (List.mem_filter.mp hp).1))]
        rw [hbal.2.1 bit hbit]
        simp only [evalSparse, hget0, Int.one_mul, Int.add_zero]
        simp only [Int.ofNat_eq_natCast]; omega
  -- 5. rFibers
  · apply rowsSat_flatMap; intro p hp
    rw [List.mem_range] at hp
    have hs_lt := hsig_len p hp
    have hs_val := hgetS p hp
    have hz_lt := hzf_len p hp
    have hz_val := hgetZ p hp
    have hhead : RowsSat [rowGe [(1 + (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) + p, 1)] 0] xs :=
      fun row hrow => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        subst hrow
        exact rowGe_sat [(1 + (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) + p, 1)] 0 xs
          (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hs_lt)
          (by simp only [evalSparse, hs_val, Int.one_mul, Int.add_zero]
              simp only [Int.ofNat_eq_natCast]; omega)
    by_cases hp0 : p = 0
    · subst hp0
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hm : w.mode
      · simp only [hm] at hcuts hhead hs_lt hs_val hz_lt hz_val ⊢
        have h0 := hcuts.1
        by_cases hr2 : w.n - 3 = 2
        · have hr2b : (w.n - 3 == 2) = true := beq_iff_eq.mpr hr2
          rw [hr2b]; simp only [↓reduceIte]
          apply rowsSat_append hhead
          apply rowsEq_sat _ _ xs (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hs_lt)
          simp only [evalSparse, hs_val, Int.one_mul, Int.add_zero]
          rw [h0.1 hr2]; rfl
        · have hr2b : (w.n - 3 == 2) = false := beq_false_of_ne hr2
          rw [hr2b]; simp only [Bool.false_eq_true, ↓reduceIte]
          apply rowsSat_append hhead
          have hne := h0.2 hr2
          intro row hrow
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
          rcases hrow with rfl | rfl
          · refine rowLe_sat _ _ xs (fun q hq => by
              rcases List.mem_cons.mp hq with h | h
              · rw [h]; exact hs_lt
              · simp only [List.mem_singleton] at h; rw [h]; exact hz_lt) ?_
            simp only [evalSparse, hs_val, hz_val, Int.one_mul, Int.add_zero]
            have hle := hne.1
            rw [Int.neg_mul]; omega
          · refine rowLe_sat _ _ xs
              (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hs_lt) ?_
            simp only [evalSparse, hs_val, Int.one_mul, Int.add_zero]
            exact Int.ofNat_le.mpr hne.2
      all_goals
        simp only [hm] at hcuts hhead hs_lt hs_val hz_lt hz_val ⊢
        apply rowsSat_append hhead
        have h0 := hcuts.1
        intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl
        refine rowLe_sat _ _ xs (fun q hq => by
          rcases List.mem_cons.mp hq with h | h
          · rw [h]; exact hs_lt
          · simp only [List.mem_singleton] at h; rw [h]; exact hz_lt) ?_
        simp only [evalSparse, hs_val, hz_val, Int.one_mul, Int.add_zero]
        rw [Int.neg_mul]; omega
    · have hp_ne0 : (p == 0) = false := beq_false_of_ne hp0
      simp only [hp_ne0, Bool.false_eq_true, ↓reduceIte]
      have hcutp := hcuts.2 p (by omega) hp
      cases hm : w.mode <;>
      · simp only [hm] at hcutp hhead hs_lt hs_val hz_lt hz_val hp ⊢
        split at hcutp <;> split
        · apply rowsSat_append hhead
          apply rowsSat_map; intro seg hseg
          rcases seg with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
          refine rowLe_sat _ _ xs (fun q hq => by
            rcases List.mem_cons.mp hq with h | h
            · rw [h]; exact hs_lt
            · simp only [List.mem_singleton] at h; rw [h]; exact hz_lt) ?_
          simp only [evalSparse, hs_val, hz_val, Int.add_zero]
          have hseg_sat := hcutp.2 ((x1, y1), (x2, y2)) hseg
          dsimp only at hseg_sat
          rw [Int.neg_mul]; omega
        · rename_i h1 h2; exact False.elim (h2 h1)
        · rename_i h1 h2; exact False.elim (h1 h2)
        · rename_i hlow _
          have hc2_spec : (match w.mode with | .K_eq_3 => c2Idx3 p | _ => c2Idx4 p) < xs.length ∧
              xs.getD (match w.mode with | .K_eq_3 => c2Idx3 p | _ => c2Idx4 p) 0 =
                Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                  (fiberTrace w.F' (critMask w.F' w.t) p))
                  (sdiffMask (unionAll w.F') (critMask w.F' w.t))) := by
            first
            | (have hp_mem : p ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat) := by
                rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
               simpa [hm] using vec_getD_c2_k3 w hm p hp_mem)
            | (have hchk_list : (List.range 16).all (fun q =>
                  if q == 0 || pop4 q ≤ 1 then true
                  else q ∈ ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] : List Nat)) = true := by
                decide
               have hq := (List.all_eq_true.mp hchk_list) p (List.mem_range.mpr hp)
               have hnot : (p == 0 || pop4 p ≤ 1) = false := by simp [hp0, hlow]
               rw [hnot] at hq
               have hp_mem : p ∈ ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] : List Nat) := by simpa using hq
               simpa [hm] using vec_getD_c2_k4 w (by simp [hm]) p hp_mem)
          simp only [hm] at hc2_spec
          have hc2_lt := hc2_spec.1
          have hc2_val := hc2_spec.2
          have hbase2_sat : ∀ (c2i sigi p2n : Nat),
              c2i < xs.length → xs.getD c2i 0 = Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                (fiberTrace w.F' (critMask w.F' w.t) p)) (sdiffMask (unionAll w.F') (critMask w.F' w.t))) →
              sigi < xs.length → xs.getD sigi 0 = Int.ofNat (avoidSum (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                (fiberTrace w.F' (critMask w.F' w.t) p)) →
              c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                (fiberTrace w.F' (critMask w.F' w.t) p)) (sdiffMask (unionAll w.F') (critMask w.F' w.t)) ≤ p2n →
              Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                (fiberTrace w.F' (critMask w.F' w.t) p)) (sdiffMask (unionAll w.F') (critMask w.F' w.t))) -
                Int.ofNat p2n * Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) p).length ≤ -Int.ofNat p2n →
              Int.ofNat (avoidSum (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                (fiberTrace w.F' (critMask w.F' w.t) p)) -
                Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) p).length -
                Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
                  (fiberTrace w.F' (critMask w.F' w.t) p)) (sdiffMask (unionAll w.F') (critMask w.F' w.t))) ≤ -1 →
              RowsSat [
                rowGe [(c2i, 1)] 0,
                rowLe [(c2i, 1)] (Int.ofNat p2n),
                rowLe [(c2i, 1), (1 + p, -Int.ofNat p2n)] (-Int.ofNat p2n),
                rowLe [(sigi, 1), (1 + p, -1), (c2i, -1)] (-1)] xs := by
            intro c2i sigi p2n hc2l hc2v hsigl hsigv h1 h2 h3 row hrow
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
            rcases hrow with rfl | rfl | rfl | rfl
            · exact rowGe_sat _ 0 xs
                (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hc2l)
                (by simp only [evalSparse, hc2v, Int.one_mul, Int.add_zero]
                    simp only [Int.ofNat_eq_natCast]; omega)
            · exact rowLe_sat _ _ xs
                (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hc2l)
                (by simp only [evalSparse, hc2v, Int.one_mul, Int.add_zero]; exact Int.ofNat_le.mpr h1)
            · refine rowLe_sat _ _ xs (fun q hq => by
                rcases List.mem_cons.mp hq with h | h
                · rw [h]; exact hc2l
                · simp only [List.mem_singleton] at h; rw [h]; exact hz_lt) ?_
              simp only [evalSparse, hc2v, hz_val, Int.one_mul, Int.add_zero]
              rw [Int.neg_mul]; omega
            · refine rowLe_sat _ _ xs (fun q hq => by
                rcases List.mem_cons.mp hq with h | h
                · rw [h]; exact hsigl
                · rcases List.mem_cons.mp h with h | h
                  · rw [h]; exact hz_lt
                  · simp only [List.mem_singleton] at h; rw [h]; exact hc2l) ?_
              simp only [evalSparse, hsigv, hz_val, hc2v, Int.one_mul, Int.add_zero]; omega
          have htop_ge : ∀ a b : Nat, 1 + a + b ≥ a + 1 := fun a b => by omega
          simp only [htop_ge, ↓reduceIte] at hcutp ⊢
          apply rowsSat_append
          · by_cases hkm : p = (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) - 1
            · simp only [hm] at hkm
              have hkmb : (p == (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) - 1) = true := by
                simp only [hm]; exact beq_iff_eq.mpr hkm
              simp only [hm] at hkmb
              simp only [hkmb, ↓reduceIte] at hcutp ⊢
              split <;> rename_i hempty
              · apply rowsSat_append
                · apply rowsSat_append hhead
                  exact hbase2_sat _ _ _ hc2_lt hc2_val hs_lt hs_val hcutp.1 hcutp.2.1 hcutp.2.2.1
                · intro row hrow
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
                  subst hrow
                  refine rowLe_sat _ _ xs
                    (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hs_lt) ?_
                  simp only [evalSparse, hs_val, Int.one_mul, Int.add_zero]
                  exact hcutp.2.2.2.2.1 hempty
              · apply rowsSat_append hhead
                exact hbase2_sat _ _ _ hc2_lt hc2_val hs_lt hs_val hcutp.1 hcutp.2.1 hcutp.2.2.1
            · simp only [hm] at hkm
              have hkmb : (p == (1 <<< (match w.mode with | .K_eq_3 => 3 | _ => 4)) - 1) = false := by
                simp only [hm]; exact beq_false_of_ne hkm
              simp only [hm] at hkmb
              simp only [hkmb, Bool.false_eq_true, ↓reduceIte] at hcutp ⊢
              split <;> rename_i hempty
              · apply rowsSat_append
                · apply rowsSat_append hhead
                  exact hbase2_sat _ _ _ hc2_lt hc2_val hs_lt hs_val hcutp.1 hcutp.2.1 hcutp.2.2.1
                · intro row hrow
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
                  subst hrow
                  refine rowLe_sat _ _ xs
                    (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hs_lt) ?_
                  simp only [evalSparse, hs_val, Int.one_mul, Int.add_zero]
                  exact hcutp.2.2.2.2.1 hempty
              · apply rowsSat_append hhead
                exact hbase2_sat _ _ _ hc2_lt hc2_val hs_lt hs_val hcutp.1 hcutp.2.1 hcutp.2.2.1
          · apply rowsSat_map; intro seg hseg
            rcases seg with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
            refine rowLe_sat _ _ xs (fun q hq => by
              rcases List.mem_cons.mp hq with h | h
              · rw [h]; exact hs_lt
              · simp only [List.mem_singleton] at h; rw [h]; exact hz_lt) ?_
            simp only [evalSparse, hs_val, hz_val, Int.add_zero]
            have hseg_sat := hcutp.2.2.2.2.2 ((x1, y1), (x2, y2)) hseg
            dsimp only at hseg_sat
            rw [Int.neg_mul]; omega
  -- 6. rOrbit
  · cases hm : w.mode
    · have hk3 := lem_p4_k3_venn_and_prod35 w hm
      dsimp only at hk3
      simp only [hm] at hk3 hzf_len hsig_len hgetZ hgetS ⊢
      have hv_lt : ∀ idx < 8, 24 + idx < xs.length := fun idx hidx => by
        dsimp only [xs]; rw [hxlen, hm]; dsimp only; omega
      have hv_val : ∀ idx < 8, xs.getD (24 + idx) 0 = Int.ofNat (vennBucket w idx) := fun idx hidx =>
        vec_getD_v_k3 w hm idx hidx
      have hc2_mem : ∀ p ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat),
          c2Idx3 p < xs.length ∧
          xs.getD (c2Idx3 p) 0 = Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
            (fiberTrace w.F' (critMask w.F' w.t) p))
            (sdiffMask (unionAll w.F') (critMask w.F' w.t))) :=
        fun p hp => vec_getD_c2_k3 w hm p hp
      refine rowsSat_append (rowsSat_append (rowsSat_append (rowsSat_append ?_ ?_) ?_) ?_) ?_
      -- rv
      · apply rowsSat_flatMap; intro idx hidx
        rw [List.mem_range] at hidx
        intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · exact rowGe_sat [(24 + idx, 1)] 0 xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hv_lt idx hidx)
            (by simp only [evalSparse, hv_val idx hidx, Int.one_mul, Int.add_zero]
                simp only [Int.ofNat_eq_natCast]; omega)
        · exact rowLe_sat [(24 + idx, 1)] _ xs
            (fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hv_lt idx hidx)
            (by simp only [evalSparse, hv_val idx hidx, Int.one_mul, Int.add_zero]
                exact Int.ofNat_le.mpr (hk3.1 idx hidx))
      -- rvSum
      · apply rowsEq_sat
        · intro q hq; rcases List.mem_map.mp hq with ⟨idx, hidx, rfl⟩; exact hv_lt idx (List.mem_range.mp hidx)
        · rw [evalSparse_map_coeff_congr (List.range 8) (fun idx => 24 + idx) 1
            xs (vennBucket w) (fun idx hidx => hv_val idx (List.mem_range.mp hidx))]
          rw [hk3.2.1]; simp
      -- r124
      · apply rowsSat_flatMap; intro p hp
        have hc2p := hc2_mem p (by simp at hp; rcases hp with rfl | rfl | rfl <;> simp)
        apply rowsEq_sat
        · intro q hq
          rcases List.mem_cons.mp hq with h | h
          · rw [h]; exact hc2p.1
          · rcases List.mem_map.mp h with ⟨idx, hidx, rfl⟩
            exact hv_lt idx (List.mem_range.mp (List.mem_filter.mp hidx).1)
        · change evalSparse ([(c2Idx3 p, 1)] ++ _) xs = 0
          rw [evalSparse_append, evalSparse_map_coeff_congr _ (fun idx => 24 + idx) (-1)
            xs (vennBucket w)
            (fun idx hidx => hv_val idx (List.mem_range.mp (List.mem_filter.mp hidx).1))]
          rw [← hk3.2.2.1 p hp]
          simp only [evalSparse, hc2p.2, Int.one_mul, Int.add_zero]
          simp only [Int.ofNat_eq_natCast]; omega
      -- r356
      · apply rowsSat_flatMap; intro p hp
        have hc2p := hc2_mem p (by simp at hp; rcases hp with rfl | rfl | rfl <;> simp)
        apply rowsEq_sat
        · intro q hq
          rcases List.mem_cons.mp hq with h | h
          · rw [h]; exact hc2p.1
          · rcases List.mem_map.mp h with ⟨idx, hidx, rfl⟩
            exact hv_lt idx (List.mem_range.mp (List.mem_filter.mp hidx).1)
        · change evalSparse ([(c2Idx3 p, 1)] ++ _) xs = 0
          rw [evalSparse_append, evalSparse_map_coeff_congr _ (fun idx => 24 + idx) (-1)
            xs (vennBucket w)
            (fun idx hidx => hv_val idx (List.mem_range.mp (List.mem_filter.mp hidx).1))]
          rw [← hk3.2.2.2.1 p hp]
          simp only [evalSparse, hc2p.2, Int.one_mul, Int.add_zero]
          simp only [Int.ofNat_eq_natCast]; omega
      -- r7
      · have hc2_7 := hc2_mem 7 (by simp)
        apply rowsEq_sat
        · intro q hq
          rcases List.mem_cons.mp hq with h | h
          · rw [h]; exact hc2_7.1
          · simp only [List.mem_singleton] at h; rw [h]; exact hv_lt 7 (by omega)
        · simp only [evalSparse, hc2_7.2, hv_val 7 (by omega), Int.one_mul, Int.add_zero]
          rw [hk3.2.2.2.2.1]
          simp only [Int.ofNat_eq_natCast]; omega
    all_goals (
      have hne3 : w.mode ≠ .K_eq_3 := by simp [hm]
      have hvenn := lem_p4_k4_venn w hne3
      have hn20 := lem_p4_k4_n20a_and_n19b w hne3
      dsimp only at hvenn hn20
      simp only [hm] at hvenn hn20 hzf_len hsig_len hgetZ hgetS ⊢
      let ge : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
      have hc2_mem : ∀ p ∈ ge, c2Idx4 p < xs.length ∧
          xs.getD (c2Idx4 p) 0 = Int.ofNat (c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
            (fiberTrace w.F' (critMask w.F' w.t) p))
            (sdiffMask (unionAll w.F') (critMask w.F' w.t))) :=
        fun p hp => vec_getD_c2_k4 w hne3 p hp
      have hzf16 : ∀ p < 16, 1 + p < xs.length ∧
          xs.getD (1 + p) 0 = Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) p).length :=
        fun p hp => ⟨hzf_len p (by omega), hgetZ p (by omega)⟩
      refine rowsSat_append (rowsSat_append (rowsSat_append (rowsSat_append ?_ ?_) ?_) ?_) ?_
      -- rVenn
      · apply rowsSat_flatMap; intro i hi
        rw [List.mem_range] at hi
        apply rowsSat_flatMap; intro j hj
        have hjt := List.mem_filter.mp hj
        have hj_lt : j < ge.length := List.mem_range.mp hjt.1
        have hp_mem : ge.getD i 0 ∈ ge := getD_mem_of_lt 0 hi
        have hq_mem : ge.getD j 0 ∈ ge := getD_mem_of_lt 0 hj_lt
        have hu_mem : (ge.getD i 0 ||| ge.getD j 0) ∈ ge := by
          have hall : (ge.all (fun a => ge.all (fun b => (a ||| b) ∈ ge))) = true := by decide
          exact decide_eq_true_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hall) (ge.getD i 0) hp_mem)) (ge.getD j 0) hq_mem)
        split
        · intro row hrow
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
          subst hrow
          have hcp := hc2_mem (ge.getD i 0) hp_mem
          have hcq := hc2_mem (ge.getD j 0) hq_mem
          have hcu := hc2_mem (ge.getD i 0 ||| ge.getD j 0) hu_mem
          dsimp only [ge] at hcp hcq hcu
          refine rowLe_sat _ _ xs (fun t ht => by
            rcases List.mem_cons.mp ht with h | h
            · rw [h]; exact hcp.1
            · rcases List.mem_cons.mp h with h | h
              · rw [h]; exact hcq.1
              · simp only [List.mem_singleton] at h; rw [h]; exact hcu.1) ?_
          simp only [evalSparse, hcp.2, hcq.2, hcu.2, Int.one_mul, Int.add_zero]
          have hv := hvenn.1 (ge.getD i 0) hp_mem (ge.getD j 0) hq_mem
          dsimp only [ge] at hv ⊢
          simp only [Int.ofNat_eq_natCast] at hv ⊢; omega
        · exact fun _ h => by cases h
      -- r15
      · intro row hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        subst hrow
        have hc7 := hc2_mem 7 (by simp [ge])
        have hc11 := hc2_mem 11 (by simp [ge])
        have hc13 := hc2_mem 13 (by simp [ge])
        have hc14 := hc2_mem 14 (by simp [ge])
        have hc15 := hc2_mem 15 (by simp [ge])
        refine rowLe_sat _ _ xs (fun t ht => by
          rcases List.mem_cons.mp ht with h | h
          · rw [h]; exact hc7.1
          · rcases List.mem_cons.mp h with h | h
            · rw [h]; exact hc11.1
            · rcases List.mem_cons.mp h with h | h
              · rw [h]; exact hc13.1
              · rcases List.mem_cons.mp h with h | h
                · rw [h]; exact hc14.1
                · simp only [List.mem_singleton] at h; rw [h]; exact hc15.1) ?_
        simp only [evalSparse, hc7.2, hc11.2, hc13.2, hc14.2, hc15.2, Int.one_mul, Int.add_zero]
        have hv := hvenn.2.1
        simp only [Int.ofNat_eq_natCast] at hv ⊢; omega
      -- rTops
      · apply rowsSat_map; intro top htop
        have htop_mem : top ∈ ge := by
          simp at htop; rcases htop with rfl | rfl | rfl | rfl <;> simp [ge]
        have hctop := hc2_mem top htop_mem
        refine rowLe_sat _ _ xs (fun t ht => by
          rcases List.mem_append.mp ht with h | h
          · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
            exact (hc2_mem p (List.mem_filter.mp hp).1).1
          · simp only [List.mem_singleton] at h; rw [h]; exact hctop.1) ?_
        rw [evalSparse_append, evalSparse_map_coeff_congr
          (ge.filter (fun p => pop4 p == 2 && (p &&& top) == p)) (fun p => c2Idx4 p) 1
          xs (fun p => c2Count (barFamily (sdiffMask (unionAll w.F') (critMask w.F' w.t))
            (fiberTrace w.F' (critMask w.F' w.t) p))
            (sdiffMask (unionAll w.F') (critMask w.F' w.t)))
          (fun p hp => (hc2_mem p (List.mem_filter.mp hp).1).2)]
        simp only [evalSparse, hctop.2, Int.add_zero]
        have hv := hvenn.2.2 top htop
        dsimp only [ge] at hv ⊢
        simp only [Int.ofNat_eq_natCast] at hv ⊢; omega
      -- rN20a
      · apply rowsSat_flatMap; intro i hi
        rw [List.mem_range] at hi
        apply rowsSat_map; intro j hj
        have hjt := List.mem_filter.mp hj
        have hj4 : j < 4 := List.mem_range.mp hjt.1
        have hij : i < j := decide_eq_true_eq.mp hjt.2
        have hb1 : (1 <<< i) < 16 := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
        have hb2 : (1 <<< j) < 16 := by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
        have hb12 : ((1 <<< i) ||| (1 <<< j)) < 16 := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
        have hz1 := hzf16 _ hb1
        have hz2 := hzf16 _ hb2
        have hz12 := hzf16 _ hb12
        apply rowGe_sat _ _ xs
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · rw [h]; exact hz12.1
          · rcases List.mem_cons.mp h with h | h
            · rw [h]; exact hz1.1
            · simp only [List.mem_singleton] at h; rw [h]; exact hz2.1
        · simp only [evalSparse, hz12.2, hz1.2, hz2.2, Int.one_mul, Int.add_zero]
          have h20 := hn20.1 i hi j hj4 hij
          simp only [Int.ofNat_eq_natCast] at h20 ⊢; omega )
    -- rN19b (.K4_Star)
    · have hst := hn20.2.2 trivial
      apply rowsSat_append
      · apply rowsSat_map; intro q hq
        have h1q16 : (1 ||| q) < 16 := by simp at hq; rcases hq with rfl | rfl | rfl <;> decide
        have hz1 := hzf16 1 (by decide)
        have hz1q := hzf16 (1 ||| q) h1q16
        refine rowLe_sat _ _ xs (fun t ht => by
          rcases List.mem_cons.mp ht with h | h
          · rw [h]; exact hz1.1
          · simp only [List.mem_singleton] at h; rw [h]; exact hz1q.1) ?_
        simp only [evalSparse, hz1.2, hz1q.2, Int.one_mul, Int.add_zero]
        have hle := hst.1 q hq
        simp only [Int.ofNat_eq_natCast] at hle ⊢; omega
      · apply rowsSat_flatMap; intro a ha
        apply rowsSat_flatMap; intro b hb
        by_cases hab : a = b
        · simp [hab]; exact fun _ h => by cases h
        · have hne : (a != b) = true := bne_iff_ne.mpr hab
          simp only [hne, ↓reduceIte]
          have ha16 : a < 16 := by simp at ha; rcases ha with rfl | rfl | rfl <;> decide
          have hab16 : (a ||| b) < 16 := by
            simp at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
          have h1ab16 : (1 ||| a ||| b) < 16 := by
            simp at ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
          have hza := hzf16 a ha16
          have hzab := hzf16 (a ||| b) hab16
          have hz1ab := hzf16 (1 ||| a ||| b) h1ab16
          intro row hrow
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
          subst hrow
          refine rowLe_sat _ _ xs (fun t ht => by
            rcases List.mem_cons.mp ht with h | h
            · rw [h]; exact hza.1
            · rcases List.mem_cons.mp h with h | h
              · rw [h]; exact hzab.1
              · simp only [List.mem_singleton] at h; rw [h]; exact hz1ab.1) ?_
          simp only [evalSparse, hza.2, hzab.2, hz1ab.2, Int.one_mul, Int.add_zero]
          have hle := hst.2 a ha b hb hab
          simp only [Int.ofNat_eq_natCast] at hle ⊢; omega
    -- rN19b (.K4_Triangle)
    · have hle_fn := hn20.2.1 trivial
      apply rowsSat_map; intro q hq
      have hq16 : q < 16 := by simp at hq; rcases hq with rfl | rfl | rfl <;> decide
      have hq816 : (q ||| 8) < 16 := by simp at hq; rcases hq with rfl | rfl | rfl <;> decide
      have hzq := hzf16 q hq16
      have hzq8 := hzf16 (q ||| 8) hq816
      refine rowLe_sat _ _ xs (fun t ht => by
        rcases List.mem_cons.mp ht with h | h
        · rw [h]; exact hzq.1
        · simp only [List.mem_singleton] at h; rw [h]; exact hzq8.1) ?_
      simp only [evalSparse, hzq.2, hzq8.2, Int.one_mul, Int.add_zero]
      have hle := hle_fn q hq
      simp only [Int.ofNat_eq_natCast] at hle ⊢; omega
  -- 7. rAvoid
  · cases hm : w.mode <;>
    · simp only [hm] at hsig_len hgetS hbal ⊢
      intro row hrow
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      subst hrow
      refine rowLe_sat _ _ xs (fun q hq => by
        rcases List.mem_cons.mp hq with h | h
        · rw [h]; exact hxs_pos
        · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
          exact hsig_len p (List.mem_range.mp hp)) ?_
      simp only [List.cons_append, List.nil_append, evalSparse, hget0]
      rw [evalSparse_map_coeff_congr _ (fun p => 1 + (1 <<< _) + p) (-1) xs
          (fun p => avoidSum (sdiffMask (unionAll w.F') (critMask w.F' w.t))
            (fiberTrace w.F' (critMask w.F' w.t) p))
          (fun p hp => hgetS p (List.mem_range.mp hp))]
      have hav := hbal.2.2
      rw [← ofNat_mul]
      have hav' := Int.ofNat_le.mpr hav
      simp only [Int.ofNat_eq_natCast] at hav' ⊢; omega

theorem thm_no_minimal_height5_counterexample (F : Family) :
    ¬ MinimalCounterexample 5 F := by
  intro hF
  obtain ⟨w⟩ := exists_canonical_p4_family F hF
  have hxlen := canonical_witness_vec_length w
  have hsat := canonical_rows_sat w
  have hprod : w.mode = .K_eq_3 →
      (canonical_witness_vec w).getD 4 0 ≥ 1 ∧
      (canonical_witness_vec w).getD 6 0 ≥ 1 ∧
      ((canonical_witness_vec w).getD 4 0 - 1) * ((canonical_witness_vec w).getD 6 0 - 1) ≥
        Int.ofNat (w.n - 3) := by
    intro hm
    have hk3 := lem_p4_k3_venn_and_prod35 w hm
    dsimp only at hk3
    rcases hk3 with ⟨_, _, _, _, _, h1, h2, h3⟩
    have hz3 : (canonical_witness_vec w).getD 4 0 =
        Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) 3).length := by
      simpa [hm] using vec_getD_zf w 3 (by simp [hm])
    have hz5 : (canonical_witness_vec w).getD 6 0 =
        Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) 5).length := by
      simpa [hm] using vec_getD_zf w 5 (by simp [hm])
    rw [hz3, hz5]
    have hs3 : Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) 3).length - 1 =
        Int.ofNat ((fiberTrace w.F' (critMask w.F' w.t) 3).length - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hs5 : Int.ofNat (fiberTrace w.F' (critMask w.F' w.t) 5).length - 1 =
        Int.ofNat ((fiberTrace w.F' (critMask w.F' w.t) 5).length - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    refine ⟨by simp only [Int.ofNat_eq_natCast]; omega,
            by simp only [Int.ofNat_eq_natCast]; omega, ?_⟩
    rw [hs3, hs5, ← ofNat_mul]
    exact Int.ofNat_le.mpr h3
  rcases w with ⟨F', mode, n, t, hF', hlen', hle', hU', hK', hbounds, hJI_wt, hStar, hTri⟩
  rcases hbounds with ⟨rfl, hn5, hn26⟩ | ⟨rfl, hn5, hn27⟩ | ⟨rfl, hn5, hn27⟩
  · exact thm_pillar4_all_68_shards_unsat .K_eq_3 n _ (Or.inl ⟨rfl, hn5, hn26⟩) hxlen hsat hprod
  · exact thm_pillar4_all_68_shards_unsat .K4_Star n _ (Or.inr (Or.inl ⟨rfl, hn5, hn27⟩)) hxlen hsat hprod
  · exact thm_pillar4_all_68_shards_unsat .K4_Triangle n _ (Or.inr (Or.inr ⟨rfl, hn5, hn27⟩)) hxlen hsat hprod

end FranklHeight5
