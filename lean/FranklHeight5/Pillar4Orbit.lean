import FranklHeight5.Pillar3Bridge
import FranklHeight5.OrbitsAndControls

/-!
# Pillar 4 Orbit Canonicalization

Canonicalizes any height-5 minimal counterexample `F` into a coordinate-normalized
witness `(F', mode, n, t)` with `unionAll F' = (1 <<< n) - 1`,
`critMask F' t = (1 <<< s) - 1` (`s ∈ {3, 4}`), bounded dimension (`n ≤ 26` or `27`),
weight-constrained join-irreducibles (`lem_ji_crit_card_le`), and (when `s = 4`)
`K4_Star` or `K4_Triangle` orbit embedding avoiding the forbidden weight-2 traces.
-/

namespace FranklHeight5

/-! ## Bitmask, List, and Join-Irreducible Helpers -/

private theorem memBit_two_pow_sub_one (m j : Nat) :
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
    | zero =>
      simp [memBit, Nat.testBit_zero]
    | succ j' =>
      have hsucc : Nat.testBit (2 * ((1 <<< k) - 1) + 1) (j' + 1) =
          Nat.testBit ((1 <<< k) - 1) j' := by
        rw [Nat.testBit_succ]; congr 1; omega
      change Nat.testBit (2 * ((1 <<< k) - 1) + 1) (j' + 1) = decide (j' + 1 < k + 1)
      rw [hsucc]
      change memBit j' ((1 <<< k) - 1) = decide (j' + 1 < k + 1)
      rw [ih j']
      by_cases h : j' < k <;> simp [h, Nat.succ_lt_succ_iff]

private theorem mask_eq_two_pow_sub_one {M m : Nat}
    (h : ∀ j, memBit j M = true ↔ j < m) : M = (1 <<< m) - 1 := by
  apply mask_ext.mp; intro j
  rw [memBit_two_pow_sub_one]
  by_cases hj : j < m
  · simp [hj, (h j).mpr hj]
  · simp only [hj, decide_false]
    cases hb : memBit j M with
    | false => rfl
    | true => exact absurd ((h j).mp hb) hj

private theorem nodup_append_of_disjoint_p4 {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hd : ∀ x ∈ L1, x ∉ L2) : (L1 ++ L2).Nodup := by
  induction L1 with
  | nil => simpa using h2
  | cons a t ih =>
    have ha := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    refine ⟨⟨ha.1, hd a (by simp)⟩, ih ha.2 (fun x hx => hd x (by simp [hx]))⟩

private theorem getD_append_left_p4 {α : Type} {L1 L2 : List α} {i : Nat} (d : α)
    (hi : i < L1.length) : (L1 ++ L2).getD i d = L1.getD i d := by
  induction L1 generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [List.length_cons] at hi; exact ih (by omega)

private theorem getD_append_right_p4 {α : Type} {L1 L2 : List α} {i : Nat} (d : α)
    (hi : L1.length ≤ i) : (L1 ++ L2).getD i d = L2.getD (i - L1.length) d := by
  induction L1 generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i' => simp only [List.length_cons] at hi ⊢; simpa [Nat.succ_sub_succ_eq_sub] using ih (by omega)

private theorem getD_mem_of_lt_p4 {α : Type} {L : List α} {i : Nat} (d : α) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' => exact List.mem_cons_of_mem _ (ih (by simp at hi; omega))

private theorem bits_ge1_p4 {m : Nat} (h : maskCard m ≥ 1) : ∃ x, memBit x m = true := by
  match hL : maskElems m with
  | [] => unfold maskCard at h; rw [hL] at h; simp at h
  | x :: _ => exact ⟨x, mem_maskElems.mp (by rw [hL]; simp)⟩

private theorem exists_ji_hitting_p4 {F : Family} (A : Nat) (hAF : A ∈ F)
    {x : Nat} (hxA : memBit x A = true) :
    ∃ J, J ∈ F ∧ JoinIrreducible F J ∧ memBit x J = true := by
  have hdecomp := lem_ji_decomp (maskCard A) A hAF (Nat.le_refl _)
  rw [hdecomp, memBit_unionAll, List.any_eq_true] at hxA
  rcases hxA with ⟨J, hJ_mem, hxJ⟩
  have hJ' := List.mem_filter.mp hJ_mem
  have hJp := (Bool.and_eq_true _ _).mp hJ'.2
  exact ⟨J, hJ'.1, (isJI_iff F J).mp hJp.1, hxJ⟩

/-- Every join-irreducible `J` of a height-5 minimal counterexample intersects
    the critical set `K` in at most `|K| - 2` elements (`ρ_c ≥ 3`). -/
theorem lem_ji_crit_card_le {F : Family} (hF : MinimalCounterexample 5 F)
    {t K J : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    (hK : K = critMask F t) (hJ : isJI F J = true) :
    maskCard (J &&& K) ≤ maskCard K - 2 := by
  have hrho := lem_rho_c_ge_3 hF hlen hle
  have hJ_ji : JoinIrreducible F J := (isJI_iff F J).mp hJ
  have hsd := maskCard_sdiff_general K J
  rw [Nat.and_comm K J] at hsd
  exact Classical.byContradiction fun hgt => by
    have hD_le1 : maskCard (sdiffMask K J) ≤ 1 := by omega
    by_cases hD0 : maskCard (sdiffMask K J) = 0
    · have hD_zero : sdiffMask K J = 0 := Classical.byContradiction fun hne => by
        have := maskCard_pos_iff.mpr hne; omega
      have hsub : subsetMask (critMask F t) J = true := subsetMask_iff.mpr fun x hx => by
        have hxD : memBit x (sdiffMask K J) = false := by rw [hD_zero, memBit_zero]
        have hxK : memBit x K = true := hK ▸ hx
        rw [memBit_sdiffMask, hxK, Bool.true_and, Bool.not_eq_false'] at hxD
        exact hxD
      exact hrho.1 J hJ_ji hsub
    · have hD1 : maskCard (sdiffMask K J) = 1 := by omega
      obtain ⟨x, hxD⟩ := bits_ge1_p4 (by omega : maskCard (sdiffMask K J) ≥ 1)
      have hDeq : sdiffMask K J = 1 <<< x := by
        refine (eq_of_subset_of_maskCard_eq (subsetMask_iff.mpr fun z hz => ?_)
          (by rw [maskCard_one_shiftLeft, hD1])).symm
        rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hxD
      have hxK : memBit x (critMask F t) = true := by
        rw [memBit_sdiffMask, Bool.and_eq_true] at hxD; exact hK ▸ hxD.1
      have hxU : memBit x (unionAll F) = true := ((memBit_critMask_iff F t x).mp hxK).1
      have hUF : unionAll F ∈ F := unionAll_mem hF.1.1.2.1 hF.1.1.2.2.2
      obtain ⟨J2, _, hJ2_ji, hxJ2⟩ := exists_ji_hitting_p4 (unionAll F) hUF hxU
      refine hrho.2 J J2 hJ_ji hJ2_ji fun y hyK => ?_
      cases hyJ : memBit y J with
      | true => exact Or.inl rfl
      | false =>
        have hyK' : memBit y K = true := hK ▸ hyK
        have hyD : memBit y (sdiffMask K J) = true := by
          rw [memBit_sdiffMask, hyK', hyJ]; rfl
        rw [hDeq, memBit_one_shiftLeft] at hyD
        simp only [beq_iff_eq] at hyD
        subst hyD; exact Or.inr hxJ2

/-! ## First Canonicalization: Relabel `K` to `{0..s-1}` and `U` to `{0..n-1}` -/

private theorem relabel_crit_univ {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t) :
    let K := critMask F t
    let coords := maskElems K ++ (maskElems (unionAll F)).filter (fun x => !memBit x K)
    let F1 := relabelFamily coords F
    MinimalCounterexample 5 F1 ∧ F1.length = 2 * t ∧ (∀ w, freq F1 w ≤ t) ∧
    unionAll F1 = (1 <<< maskCard (unionAll F)) - 1 ∧
    critMask F1 t = (1 <<< maskCard K) - 1 := by
  intro K coords F1
  let Slist := maskElems K
  let rest := (maskElems (unionAll F)).filter (fun x => !memBit x K)
  have hnd_c : coords.Nodup := nodup_append_of_disjoint_p4 (maskElems_nodup K)
    ((maskElems_nodup (unionAll F)).filter _) fun x hx hm => by
    have h1 := (List.mem_filter.mp hm).2
    rw [mem_maskElems.mp hx] at h1; simp at h1
  have hcov : ∀ x, memBit x (unionAll F) = true ↔ x ∈ coords := by
    intro x; constructor
    · intro hxU
      have hxm : x ∈ maskElems (unionAll F) := mem_maskElems.mpr hxU
      by_cases hxK : memBit x K = true
      · exact List.mem_append_left rest (mem_maskElems.mpr hxK)
      · exact List.mem_append_right Slist (List.mem_filter.mpr ⟨hxm, by
          cases hb : memBit x K <;> simp_all⟩)
    · intro hxc
      rcases List.mem_append.mp hxc with hxs | hxr
      · exact ((memBit_critMask_iff F t x).mp (mem_maskElems.mp hxs)).1
      · exact mem_maskElems.mp (List.mem_filter.mp hxr).1
  obtain ⟨hmin1, hlen1, hle1, hU1_iff, _, _, hcrit_lt1, hcrit_ge1⟩ :=
    relabel_minimalCounterexample hF hlen hle hnd_c hcov
  have hclen : coords.length = maskCard (unionAll F) := by
    have h1 := nodup_length_eq_of_iff hnd_c (maskElems_nodup (unionAll F))
      (fun x => by rw [mem_maskElems, ← hcov x])
    simpa [maskCard] using h1
  have hU1 : unionAll F1 = (1 <<< maskCard (unionAll F)) - 1 :=
    mask_eq_two_pow_sub_one fun j => by rw [hU1_iff j, hclen]
  have hclen_app : coords.length = Slist.length + rest.length := List.length_append
  have hSlen : Slist.length = maskCard K := rfl
  have hKs_le : maskCard K ≤ coords.length := by omega
  have hK1 : critMask F1 t = (1 <<< maskCard K) - 1 := by
    apply mask_eq_two_pow_sub_one; intro j; constructor
    · intro hjK
      by_cases hjc : j < coords.length
      · rw [hcrit_lt1 j hjc] at hjK
        exact Classical.byContradiction fun hge => by
          have hge' : Slist.length ≤ j := by omega
          have hlt_r : j - Slist.length < rest.length := by omega
          have hget : coords.getD j 0 = rest.getD (j - Slist.length) 0 :=
            getD_append_right_p4 0 hge'
          rw [hget] at hjK
          have hnot := (List.mem_filter.mp (getD_mem_of_lt_p4 0 hlt_r)).2
          rw [hjK] at hnot; simp at hnot
      · have := hcrit_ge1 j (by omega); rw [this] at hjK; cases hjK
    · intro hj
      have hjc : j < coords.length := by omega
      rw [hcrit_lt1 j hjc]
      have hjS : j < Slist.length := by omega
      have hget : coords.getD j 0 = Slist.getD j 0 := getD_append_left_p4 0 hjS
      rw [hget]
      exact mem_maskElems.mp (getD_mem_of_lt_p4 0 hjS)
  exact ⟨hmin1, hlen1, hle1, hU1, hK1⟩

/-! ## K4 Edge Graph and Finite Permutation Identities -/

def k4EdgeMask (e : Nat) : Nat :=
  match e with
  | 0 => 3 | 1 => 5 | 2 => 9 | 3 => 6 | 4 => 10 | _ => 12

def edgeEnds (e : Nat) : Nat × Nat :=
  match e with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)

def edgeMap (p : List Nat) (e : Nat) : Nat :=
  let uv := edgeEnds e
  edgeIndex (p.getD uv.1 0) (p.getD uv.2 0)

def inv4 (p : List Nat) (i : Nat) : Nat :=
  if i < 4 then p.idxOf i else i

def relabel4 (p : List Nat) (m : Nat) : Nat :=
  (List.range 4).foldl (fun acc j =>
    if m.testBit (p.idxOf j) then acc ||| (1 <<< j) else acc) 0

def edgeGraph (F : Family) : Nat :=
  (List.range 6).foldl (fun acc e =>
    if F.any (fun J => isJI F J && ((J &&& 15) == k4EdgeMask e))
    then acc ||| (1 <<< e) else acc) 0

private theorem perms4_identities :
    perms4.all (fun p =>
      p.length == 4 &&
      (List.range 4).all (fun i =>
        p.idxOf i < 4 && p.getD i 0 < 4 &&
        p.getD (p.idxOf i) 0 == i && p.idxOf (p.getD i 0) == i) &&
      (List.range 16).all (fun m1 =>
        (List.range 6).all (fun e2 =>
          !(relabel4 p m1 == k4EdgeMask e2) ||
          (List.range 6).any (fun e1 => (m1 == k4EdgeMask e1) && (edgeMap p e1 == e2))))) = true := by
  decide

private theorem memBit_foldl_or {L : List Nat} (P : Nat → Bool) (f : Nat → Nat) (acc y : Nat) :
    memBit y (L.foldl (fun acc e => if P e then acc ||| (1 <<< f e) else acc) acc) =
      (memBit y acc || L.any (fun e => P e && (y == f e))) := by
  induction L generalizing acc with
  | nil => simp
  | cons e t ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    cases hP : P e <;> simp [memBit_or, memBit_one_shiftLeft]
    cases memBit y acc <;> cases hye : (y == f e) <;> rfl

private theorem memBit_foldl_or_id {L : List Nat} (P : Nat → Bool) (acc y : Nat) :
    memBit y (L.foldl (fun acc e => if P e then acc ||| (1 <<< e) else acc) acc) =
      (memBit y acc || L.any (fun e => P e && (y == e))) :=
  memBit_foldl_or P (fun x => x) acc y

private theorem testBit_edgeGraph {F : Family} {e : Nat} (he : e < 6) :
    (edgeGraph F).testBit e = true ↔ ∃ J, isJI F J = true ∧ (J &&& 15) = k4EdgeMask e := by
  have h := @memBit_foldl_or_id (List.range 6)
    (fun e => F.any (fun J => isJI F J && ((J &&& 15) == k4EdgeMask e))) 0 e
  change (edgeGraph F).testBit e = _ at h
  rw [h, memBit_zero, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨e', _, hcond⟩
    have hp := (Bool.and_eq_true _ _).mp hcond
    have heq : e = e' := beq_iff_eq.mp hp.2
    subst heq
    obtain ⟨J, _, hJ⟩ := List.any_eq_true.mp hp.1
    have hJp := (Bool.and_eq_true _ _).mp hJ
    exact ⟨J, hJp.1, beq_iff_eq.mp hJp.2⟩
  · rintro ⟨J, hJ, hm⟩
    have hmem : J ∈ F := ((isJI_iff F J).mp hJ).1
    refine ⟨e, List.mem_range.mpr he, (Bool.and_eq_true _ _).mpr ⟨?_, beq_iff_eq.mpr rfl⟩⟩
    exact List.any_eq_true.mpr ⟨J, hmem, (Bool.and_eq_true _ _).mpr ⟨hJ, beq_iff_eq.mpr hm⟩⟩

private theorem edgeGraph_lt_64 (F : Family) : edgeGraph F < 64 := by
  have hsub : subsetMask (edgeGraph F) 63 = true := by
    rw [subsetMask_iff]; intro x hx
    unfold edgeGraph at hx
    rw [memBit_foldl_or, memBit_zero, Bool.false_or, List.any_eq_true] at hx
    rcases hx with ⟨e, he, hc⟩
    have hxlt : x < 6 := by
      rw [List.mem_range] at he
      have hxe : x = e := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hc).2
      omega
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have heq : (edgeGraph F &&& 63) = edgeGraph F := beq_iff_eq.mp hsub
  have hle : (edgeGraph F &&& 63) ≤ 63 := Nat.and_le_right
  omega

private theorem testBit_permuteGraph {p : List Nat} {g e : Nat}
    (he : e < 6) (hg : g.testBit e = true) :
    (permuteGraph p g).testBit (edgeMap p e) = true := by
  have h := @memBit_foldl_or (List.range 6) (fun e => g.testBit e) (edgeMap p) 0 (edgeMap p e)
  have heq : permuteGraph p g =
      (List.range 6).foldl (fun acc e => if g.testBit e then acc ||| (1 <<< edgeMap p e) else acc) 0 := by
    unfold permuteGraph; congr 1
  change memBit (edgeMap p e) (permuteGraph p g) = true
  rw [heq, h, memBit_zero, Bool.false_or, List.any_eq_true]
  exact ⟨e, List.mem_range.mpr he, (Bool.and_eq_true _ _).mpr ⟨hg, beq_iff_eq.mpr rfl⟩⟩

private theorem isJI_of_relabelFamily {coords : List Nat} {U : Nat} {F : Family}
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (hsub : ∀ a ∈ F, subsetMask a U = true)
    {J : Nat} (hJF : J ∈ F) (hJI : isJI (relabelFamily coords F) (relabelMask coords J) = true) :
    isJI F J = true := by
  rw [isJI_iff] at hJI ⊢
  refine ⟨hJF, fun a ha b hb hab => ?_⟩
  have ha' : relabelMask coords a ∈ relabelFamily coords F := List.mem_map.mpr ⟨a, ha, rfl⟩
  have hb' : relabelMask coords b ∈ relabelFamily coords F := List.mem_map.mpr ⟨b, hb, rfl⟩
  have hor : (relabelMask coords a ||| relabelMask coords b) = relabelMask coords J := by
    rw [← relabelMask_or, hab]
  rcases hJI.2 _ ha' _ hb' hor with heq | heq
  · exact Or.inl (relabelMask_inj hcov (hsub a ha) (hsub J hJF) heq)
  · exact Or.inr (relabelMask_inj hcov (hsub b hb) (hsub J hJF) heq)

private theorem relabel4_eq_and15 {p : List Nat} {n J1 : Nat} (hn : 4 ≤ n)
    (hp : ∀ i < 4, p.idxOf i < 4) :
    (relabelMask ((List.range n).map (inv4 p)) J1 &&& 15) = relabel4 p (J1 &&& 15) := by
  apply mask_ext.mp; intro j
  rw [memBit_and, memBit_relabelMask]
  have hlen : ((List.range n).map (inv4 p)).length = n := by simp
  have h15 : ∀ k, memBit k 15 = decide (k < 4) := by
    simpa using memBit_two_pow_sub_one 4
  rw [h15 j]
  have hfold := @memBit_foldl_or_id (List.range 4) (fun k => (J1 &&& 15).testBit (p.idxOf k)) 0 j
  change _ = memBit j (relabel4 p (J1 &&& 15))
  unfold relabel4
  rw [hfold, memBit_zero, Bool.false_or]
  by_cases hj4 : j < 4
  · have hjn : j < n := by omega
    rw [hlen]; simp only [hjn, ↓reduceIte, hj4, decide_true, Bool.and_true]
    have hget : ((List.range n).map (inv4 p)).getD j 0 = p.idxOf j := by
      have : ((List.range n).map (inv4 p))[j]? = some (inv4 p j) := by
        rw [List.getElem?_map, List.getElem?_range hjn]; rfl
      rw [List.getD_eq_getElem?_getD, this]; dsimp [inv4]; simp [hj4]
    rw [hget]
    cases hbit : memBit (p.idxOf j) J1 with
    | false =>
      symm; rw [List.any_eq_false]
      intro k hk; rw [List.mem_range] at hk
      by_cases hjk : j = k
      · subst hjk
        rw [show (J1 &&& 15).testBit (p.idxOf j) = memBit (p.idxOf j) (J1 &&& 15) from rfl,
            memBit_and, hbit, Bool.false_and]
        simp
      · simp [beq_false_of_ne hjk]
    | true =>
      symm; rw [List.any_eq_true]
      refine ⟨j, List.mem_range.mpr hj4, (Bool.and_eq_true _ _).mpr ⟨?_, beq_iff_eq.mpr rfl⟩⟩
      change memBit (p.idxOf j) (J1 &&& 15) = true
      rw [memBit_and, h15, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hbit, hp j hj4⟩
  · simp only [hj4, decide_false, Bool.and_false]
    symm; rw [List.any_eq_false]
    intro k hk; rw [List.mem_range] at hk
    have hne : j ≠ k := by omega
    simp [beq_false_of_ne hne]

/-! ## Canonical Witness & Main Theorem -/

structure CanonicalP4Witness where
  F' : Family
  mode : P4Orbit
  n : Nat
  t : Nat
  hF' : MinimalCounterexample 5 F'
  hlen' : F'.length = 2 * t
  hle' : ∀ w, freq F' w ≤ t
  hU' : unionAll F' = (1 <<< n) - 1
  hK' : critMask F' t = (1 <<< (match mode with | .K_eq_3 => 3 | _ => 4)) - 1
  hbounds : (mode = .K_eq_3 ∧ 5 ≤ n ∧ n ≤ 26) ∨
            (mode = .K4_Star ∧ 5 ≤ n ∧ n ≤ 27) ∨
            (mode = .K4_Triangle ∧ 5 ≤ n ∧ n ≤ 27)
  hJI_wt : ∀ J, isJI F' J = true →
    match mode with | .K_eq_3 => maskCard (J &&& 7) ≤ 1 | _ => maskCard (J &&& 15) ≤ 2
  hStar : mode = .K4_Star → ∀ J, isJI F' J = true →
    (J &&& 15) ≠ 6 ∧ (J &&& 15) ≠ 10 ∧ (J &&& 15) ≠ 12
  hTri : mode = .K4_Triangle → ∀ J, isJI F' J = true →
    (J &&& 15) ≠ 9 ∧ (J &&& 15) ≠ 10 ∧ (J &&& 15) ≠ 12

theorem exists_canonical_p4_family (F : Family) (hF : MinimalCounterexample 5 F) :
    Nonempty CanonicalP4Witness := by
  obtain ⟨t, _, hlen, hle, _⟩ := lem_even_and_critical_three hF
  have hn5 := lem_min5_n_ge_5 hF
  have hr23 := thm_r_le_23 hF hlen hle
  have hKU : subsetMask (critMask F t) (unionAll F) = true :=
    subsetMask_iff.mpr fun z hz => ((memBit_critMask_iff F t z).mp hz).1
  have hsd := maskCard_sdiff hKU
  obtain ⟨hF1, hlen1, hle1, hU1, hK1⟩ := relabel_crit_univ hF hlen hle
  let n := maskCard (unionAll F)
  rcases thm_k_eq_3_or_4 hF hlen hle with hKs | hKs
  · rw [hKs] at hK1
    refine ⟨{
      F' := _, mode := .K_eq_3, n := n, t := t
      hF' := hF1, hlen' := hlen1, hle' := hle1, hU' := hU1, hK' := hK1
      hbounds := Or.inl ⟨rfl, hn5, by omega⟩
      hJI_wt := fun J hJ => by
        have h := lem_ji_crit_card_le hF1 hlen1 hle1 hK1.symm hJ
        simpa [show maskCard 7 = 3 from by decide] using h
      hStar := fun h => by cases h
      hTri := fun h => by cases h
    }⟩
  · rw [hKs] at hK1
    change critMask _ t = 15 at hK1
    let F1 := relabelFamily
      (maskElems (critMask F t) ++ (maskElems (unionAll F)).filter (fun x => !memBit x (critMask F t))) F
    change MinimalCounterexample 5 F1 at hF1
    change F1.length = 2 * t at hlen1
    change ∀ w, freq F1 w ≤ t at hle1
    change unionAll F1 = (1 <<< n) - 1 at hU1
    change critMask F1 t = 15 at hK1
    let g := edgeGraph F1
    have hg64 : g < 64 := edgeGraph_lt_64 F1
    have hg_free : is2K2Free g = true := by
      have hdisj : ∀ e1 e2, e1 < 6 → e2 < 6 → (k4EdgeMask e1 ||| k4EdgeMask e2) = 15 →
          (!(g.testBit e1 && g.testBit e2)) = true := by
        intro e1 e2 he1 he2 h15
        cases hb1 : g.testBit e1 <;> cases hb2 : g.testBit e2
        all_goals try rfl
        exfalso
        obtain ⟨J1, hJ1, hm1⟩ := (testBit_edgeGraph he1).mp hb1
        obtain ⟨J2, hJ2, hm2⟩ := (testBit_edgeGraph he2).mp hb2
        refine (lem_rho_c_ge_3 hF1 hlen1 hle1).2 J1 J2
          ((isJI_iff F1 J1).mp hJ1) ((isJI_iff F1 J2).mp hJ2) fun x hx => ?_
        rw [hK1] at hx
        have hor : memBit x (k4EdgeMask e1 ||| k4EdgeMask e2) = true := h15 ▸ hx
        rw [memBit_or, Bool.or_eq_true] at hor
        rcases hor with hx1 | hx2
        · rw [← hm1, memBit_and, Bool.and_eq_true] at hx1; exact Or.inl hx1.1
        · rw [← hm2, memBit_and, Bool.and_eq_true] at hx2; exact Or.inr hx2.1
      unfold is2K2Free
      rw [hdisj 0 5 (by decide) (by decide) (by decide),
          hdisj 1 4 (by decide) (by decide) (by decide),
          hdisj 2 3 (by decide) (by decide) (by decide)]
      rfl
    have hmem_free : g ∈ (List.range 64).filter is2K2Free :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hg64, hg_free⟩
    have hprop := prop_two_orbit_classification
    unfold checkTwoOrbitClassification at hprop
    have hall_emb := ((Bool.and_eq_true _ _).mp hprop).2
    have hemb : embedsIntoOrbits g = true := List.all_eq_true.mp hall_emb g hmem_free
    unfold embedsIntoOrbits at hemb
    obtain ⟨p, hp_mem, hp_emb⟩ := List.any_eq_true.mp hemb
    have hp_id := List.all_eq_true.mp perms4_identities p hp_mem
    have hp_p1 := (Bool.and_eq_true _ _).mp hp_id
    have hp_p2 := (Bool.and_eq_true _ _).mp hp_p1.1
    have hp_all4 : ∀ i < 4, p.idxOf i < 4 ∧ p.getD i 0 < 4 ∧
        p.getD (p.idxOf i) 0 = i ∧ p.idxOf (p.getD i 0) = i := fun i hi => by
      have h := List.all_eq_true.mp hp_p2.2 i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    have hp_idx : ∀ i < 4, p.idxOf i < 4 := fun i hi => (hp_all4 i hi).1
    have hp_get4 : ∀ i < 4, p.getD i 0 < 4 := fun i hi => (hp_all4 i hi).2.1
    have hp_get_idx : ∀ i < 4, p.getD (p.idxOf i) 0 = i := fun i hi => (hp_all4 i hi).2.2.1
    have hp_idx_get : ∀ i < 4, p.idxOf (p.getD i 0) = i := fun i hi => (hp_all4 i hi).2.2.2
    have hp_edge : ∀ m1 < 16, ∀ e2 < 6, relabel4 p m1 = k4EdgeMask e2 →
        ∃ e1 < 6, m1 = k4EdgeMask e1 ∧ edgeMap p e1 = e2 := fun m1 hm1 e2 he2 hrel => by
      have h1 := List.all_eq_true.mp
        (List.all_eq_true.mp hp_p1.2 m1 (List.mem_range.mpr hm1)) e2 (List.mem_range.mpr he2)
      rw [Bool.or_eq_true] at h1
      rcases h1 with hfalse | hex
      · simp [hrel] at hfalse
      · obtain ⟨e1, he1, hc⟩ := List.any_eq_true.mp hex
        have hcp := (Bool.and_eq_true _ _).mp hc
        exact ⟨e1, List.mem_range.mp he1, beq_iff_eq.mp hcp.1, beq_iff_eq.mp hcp.2⟩
    let coords2 := (List.range n).map (inv4 p)
    have hnd2 : coords2.Nodup := nodup_map_of_injOn List.nodup_range fun a ha b hb heq => by
      rw [List.mem_range] at ha hb
      dsimp only [inv4] at heq
      by_cases ha4 : a < 4 <;> by_cases hb4 : b < 4
      · simp only [ha4, hb4, ↓reduceIte] at heq
        rw [← hp_get_idx a ha4, heq, hp_get_idx b hb4]
      · simp only [ha4, hb4, ↓reduceIte] at heq; have := hp_idx a ha4; omega
      · simp only [ha4, hb4, ↓reduceIte] at heq; have := hp_idx b hb4; omega
      · simp only [ha4, hb4, ↓reduceIte] at heq; exact heq
    have hcov2 : ∀ x, memBit x (unionAll F1) = true ↔ x ∈ coords2 := by
      intro x; rw [hU1, memBit_two_pow_sub_one, decide_eq_true_eq]
      constructor
      · intro hx
        rw [List.mem_map]
        by_cases hx4 : x < 4
        · refine ⟨p.getD x 0, List.mem_range.mpr (by have := hp_get4 x hx4; omega), ?_⟩
          dsimp only [inv4]
          split
          · exact hp_idx_get x hx4
          · have := hp_get4 x hx4; omega
        · exact ⟨x, List.mem_range.mpr hx, by dsimp [inv4]; simp [hx4]⟩
      · intro hx
        rw [List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        rw [List.mem_range] at hy
        dsimp only [inv4]
        split
        · have := hp_idx y (by assumption); omega
        · exact hy
    obtain ⟨hF2, hlen2, hle2, hU2_iff, _, _, hcrit_lt2, hcrit_ge2⟩ :=
      relabel_minimalCounterexample hF1 hlen1 hle1 hnd2 hcov2
    let F2 := relabelFamily coords2 F1
    change MinimalCounterexample 5 F2 at hF2
    change F2.length = 2 * t at hlen2
    change ∀ w, freq F2 w ≤ t at hle2
    have hclen2 : coords2.length = n := by simp [coords2]
    have hU2 : unionAll F2 = (1 <<< n) - 1 :=
      mask_eq_two_pow_sub_one fun j => by rw [hU2_iff j, hclen2]
    have hK2 : critMask F2 t = 15 := by
      rw [show (15 : Nat) = (1 <<< 4) - 1 from by decide]
      apply mask_eq_two_pow_sub_one; intro j
      by_cases hj4 : j < 4
      · have hjn : j < coords2.length := by omega
        rw [hcrit_lt2 j hjn, hK1]
        have hget : coords2.getD j 0 = p.idxOf j := by
          have : coords2[j]? = some (inv4 p j) := by
            dsimp [coords2]; rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
          rw [List.getD_eq_getElem?_getD, this]; dsimp [inv4]; simp [hj4]
        rw [hget, show (15 : Nat) = (1 <<< 4) - 1 from by decide, memBit_two_pow_sub_one, decide_eq_true_eq]
        exact ⟨fun _ => hj4, fun _ => hp_idx j hj4⟩
      · constructor
        · intro hjK
          by_cases hjc : j < coords2.length
          · rw [hcrit_lt2 j hjc, hK1, show (15 : Nat) = (1 <<< 4) - 1 from by decide,
              memBit_two_pow_sub_one, decide_eq_true_eq] at hjK
            have hget : coords2.getD j 0 = j := by
              have : coords2[j]? = some (inv4 p j) := by
                dsimp [coords2]; rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
              rw [List.getD_eq_getElem?_getD, this]; dsimp [inv4]; simp [hj4]
            rw [hget] at hjK; omega
          · have := hcrit_ge2 j (by omega); rw [this] at hjK; cases hjK
        · intro hj; omega
    have hcov_idx2 : ∀ x, memBit x (unionAll F1) = true → ∃ i < coords2.length, coords2.getD i 0 = x := by
      intro x hx
      obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp ((hcov2 x).mp hx)
      exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hid⟩
    have hforbid : ∀ J2, isJI F2 J2 = true → ∀ e2 < 6, (J2 &&& 15) = k4EdgeMask e2 →
        (permuteGraph p g).testBit e2 = true := by
      intro J2 hJ2 e2 he2 hmask
      have hJ2_mem : J2 ∈ F2 := ((isJI_iff F2 J2).mp hJ2).1
      rw [show F2 = relabelFamily coords2 F1 from rfl, relabelFamily, List.mem_map] at hJ2_mem
      rcases hJ2_mem with ⟨J1, hJ1_mem, rfl⟩
      have hJ1 : isJI F1 J1 = true :=
        isJI_of_relabelFamily hcov_idx2 (fun a ha => subset_unionAll ha) hJ1_mem hJ2
      rw [relabel4_eq_and15 (by omega) hp_idx] at hmask
      have hJ1_lt : (J1 &&& 15) < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      obtain ⟨e1, he1, hm1, hem⟩ := hp_edge (J1 &&& 15) hJ1_lt e2 he2 hmask
      have hg1 : g.testBit e1 = true := (testBit_edgeGraph he1).mpr ⟨J1, hJ1, hm1⟩
      rw [← hem]
      exact testBit_permuteGraph he1 hg1
    have hJI_wt2 : ∀ J, isJI F2 J = true → maskCard (J &&& 15) ≤ 2 := fun J hJ => by
      have h := lem_ji_crit_card_le hF2 hlen2 hle2 hK2.symm hJ
      simpa [show maskCard 15 = 4 from by decide] using h
    rcases Bool.or_eq_true _ _ |>.mp hp_emb with hstar | htri
    · refine ⟨{
        F' := F2, mode := .K4_Star, n := n, t := t
        hF' := hF2, hlen' := hlen2, hle' := hle2, hU' := hU2, hK' := hK2
        hbounds := Or.inr (Or.inl ⟨rfl, hn5, by omega⟩)
        hJI_wt := hJI_wt2
        hStar := fun _ J hJ => by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hb := memBit_of_subsetMask hstar (hforbid J hJ 3 (by decide) h)
            change k4StarMask.testBit 3 = true at hb
            rw [show k4StarMask.testBit 3 = false from by decide] at hb; cases hb
          · have hb := memBit_of_subsetMask hstar (hforbid J hJ 4 (by decide) h)
            change k4StarMask.testBit 4 = true at hb
            rw [show k4StarMask.testBit 4 = false from by decide] at hb; cases hb
          · have hb := memBit_of_subsetMask hstar (hforbid J hJ 5 (by decide) h)
            change k4StarMask.testBit 5 = true at hb
            rw [show k4StarMask.testBit 5 = false from by decide] at hb; cases hb
        hTri := fun h => by cases h
      }⟩
    · refine ⟨{
        F' := F2, mode := .K4_Triangle, n := n, t := t
        hF' := hF2, hlen' := hlen2, hle' := hle2, hU' := hU2, hK' := hK2
        hbounds := Or.inr (Or.inr ⟨rfl, hn5, by omega⟩)
        hJI_wt := hJI_wt2
        hStar := fun h => by cases h
        hTri := fun _ J hJ => by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hb := memBit_of_subsetMask htri (hforbid J hJ 2 (by decide) h)
            change k4TriMask.testBit 2 = true at hb
            rw [show k4TriMask.testBit 2 = false from by decide] at hb; cases hb
          · have hb := memBit_of_subsetMask htri (hforbid J hJ 4 (by decide) h)
            change k4TriMask.testBit 4 = true at hb
            rw [show k4TriMask.testBit 4 = false from by decide] at hb; cases hb
          · have hb := memBit_of_subsetMask htri (hforbid J hJ 5 (by decide) h)
            change k4TriMask.testBit 5 = true at hb
            rw [show k4TriMask.testBit 5 = false from by decide] at hb; cases hb
      }⟩

end FranklHeight5