import FranklHeight5.Basic

/-!
# Bitmask Set Algebra, Finite Counting, Bipartite Matching, and Coordinate Relabeling

Self-contained zero-dependency toolkit over `Nat` bitmasks and `List` families,
providing extensionality, `maskElems` / `maskCard`, set difference, finite union/inter,
pigeonhole / injection counting, pairwise-disjoint packing, a 15-line bipartite
connected-component edge bound, discrete Cauchy-Schwarz, sorting, and coordinate relabeling.
-/

namespace FranklHeight5

/-! ## Basic Bitwise Extensionality and Set Algebra -/

theorem nat_lt_two_pow_self (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem testBit_false_of_ge {m x : Nat} (hx : m ≤ x) : m.testBit x = false := by
  have h1 : m < 2 ^ m := nat_lt_two_pow_self m
  have h2 : 2 ^ m ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) hx
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 h2)

theorem mask_ext {a b : Nat} : (∀ x, memBit x a = memBit x b) ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq h, fun h x => by subst h; rfl⟩

theorem memBit_zero (x : Nat) : memBit x 0 = false :=
  Nat.zero_testBit x

theorem memBit_or (x a b : Nat) : memBit x (a ||| b) = (memBit x a || memBit x b) :=
  Nat.testBit_or a b x

theorem memBit_and (x a b : Nat) : memBit x (a &&& b) = (memBit x a && memBit x b) :=
  Nat.testBit_and a b x

theorem memBit_one_shiftLeft (x y : Nat) : memBit y (1 <<< x) = (y == x) := by
  unfold memBit
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases h : y = x
  · subst h
    simp [Nat.testBit_two_pow_self]
  · simp [Nat.testBit_two_pow_of_ne (Ne.symm h), h]

theorem subsetMask_iff {a b : Nat} :
    subsetMask a b = true ↔ ∀ x, memBit x a = true → memBit x b = true := by
  unfold subsetMask
  rw [beq_iff_eq]
  constructor
  · intro hab x hxa
    have h1 := congrArg (memBit x) hab
    rw [memBit_and, hxa, Bool.true_and] at h1
    exact h1
  · intro h
    apply mask_ext.mp
    intro x
    rw [memBit_and]
    cases ha : memBit x a with
    | false => simp
    | true => simp [h x ha]

theorem subsetMask_refl (a : Nat) : subsetMask a a = true :=
  subsetMask_iff.mpr fun _ h => h

theorem subsetMask_trans {a b c : Nat}
    (hab : subsetMask a b = true) (hbc : subsetMask b c = true) :
    subsetMask a c = true :=
  subsetMask_iff.mpr fun x hx => subsetMask_iff.mp hbc x (subsetMask_iff.mp hab x hx)

theorem subsetMask_antisymm {a b : Nat}
    (hab : subsetMask a b = true) (hba : subsetMask b a = true) : a = b := by
  apply mask_ext.mp
  intro x
  cases ha : memBit x a with
  | true => simp [subsetMask_iff.mp hab x ha]
  | false =>
    cases hb : memBit x b with
    | false => rfl
    | true =>
      have := subsetMask_iff.mp hba x hb
      rw [ha] at this
      cases this

theorem subsetMask_or_left (a b : Nat) : subsetMask a (a ||| b) = true :=
  subsetMask_iff.mpr fun x hx => by rw [memBit_or, hx, Bool.true_or]

theorem subsetMask_or_right (a b : Nat) : subsetMask b (a ||| b) = true :=
  subsetMask_iff.mpr fun x hx => by rw [memBit_or, hx, Bool.or_true]

theorem subsetMask_and_left (a b : Nat) : subsetMask (a &&& b) a = true :=
  subsetMask_iff.mpr fun x hx => by
    rw [memBit_and] at hx
    exact ((Bool.and_eq_true _ _).mp hx).1

theorem subsetMask_and_right (a b : Nat) : subsetMask (a &&& b) b = true :=
  subsetMask_iff.mpr fun x hx => by
    rw [memBit_and] at hx
    exact ((Bool.and_eq_true _ _).mp hx).2

theorem or_subsetMask_iff {a b c : Nat} :
    subsetMask (a ||| b) c = true ↔ subsetMask a c = true ∧ subsetMask b c = true := by
  simp only [subsetMask_iff, memBit_or, Bool.or_eq_true]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨ha, hb⟩ x (hx | hx)
    · exact ha x hx
    · exact hb x hx

theorem strictSubsetMask_iff {a b : Nat} :
    strictSubsetMask a b = true ↔ a ≠ b ∧ subsetMask a b = true := by
  unfold strictSubsetMask
  simp [Bool.and_eq_true, bne_iff_ne]

theorem strictSubsetMask_trans {a b c : Nat}
    (hab : strictSubsetMask a b = true) (hbc : strictSubsetMask b c = true) :
    strictSubsetMask a c = true := by
  rw [strictSubsetMask_iff] at hab hbc ⊢
  refine ⟨fun heq => hab.1 (subsetMask_antisymm hab.2 (heq ▸ hbc.2)), subsetMask_trans hab.2 hbc.2⟩

theorem strictSubset_subset_strict {a b c : Nat}
    (hab : strictSubsetMask a b = true) (hbc : subsetMask b c = true) :
    strictSubsetMask a c = true := by
  rw [strictSubsetMask_iff] at hab ⊢
  exact ⟨fun heq => hab.1 (subsetMask_antisymm hab.2 (heq ▸ hbc)), subsetMask_trans hab.2 hbc⟩

theorem subset_strictSubset_strict {a b c : Nat}
    (hab : subsetMask a b = true) (hbc : strictSubsetMask b c = true) :
    strictSubsetMask a c = true := by
  rw [strictSubsetMask_iff] at hbc ⊢
  exact ⟨fun heq => hbc.1 (subsetMask_antisymm hbc.2 (heq ▸ hab)), subsetMask_trans hab hbc.2⟩

/-! ## `maskElems`, `maskCard`, and Set Difference `sdiffMask` -/

def maskElems (m : Nat) : List Nat :=
  (List.range m).filter (fun x => memBit x m)

def maskCard (m : Nat) : Nat :=
  (maskElems m).length

theorem maskElems_nodup (m : Nat) : (maskElems m).Nodup :=
  (List.nodup_range).filter _

theorem mem_maskElems {x m : Nat} : x ∈ maskElems m ↔ memBit x m = true := by
  unfold maskElems
  rw [List.mem_filter, List.mem_range]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    exact Classical.byContradiction fun hlt => by
      have hge : m ≤ x := Nat.le_of_not_lt hlt
      have hf : memBit x m = false := testBit_false_of_ge hge
      rw [hf] at h
      cases h

def sdiffMask (b a : Nat) : Nat :=
  (maskElems b).foldl (fun acc x => if memBit x a then acc else acc ||| (1 <<< x)) 0

private theorem memBit_sdiffMask_foldl (L : List Nat) (acc a y : Nat) :
    memBit y (L.foldl (fun acc x => if memBit x a then acc else acc ||| (1 <<< x)) acc) =
      (memBit y acc || (L.any (fun x => decide (y = x) && !memBit x a))) := by
  induction L generalizing acc with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hxa : memBit x a = true
    · simp [hxa]
    · have hxaf : memBit x a = false := Bool.eq_false_iff.mpr hxa
      simp only [hxaf, Bool.false_eq_true, ↓reduceIte, memBit_or, memBit_one_shiftLeft, Bool.not_false,
        Bool.and_true]
      cases memBit y acc <;> by_cases hyx : y = x <;> simp [hyx]

theorem memBit_sdiffMask {x b a : Nat} :
    memBit x (sdiffMask b a) = (memBit x b && !memBit x a) := by
  unfold sdiffMask
  rw [memBit_sdiffMask_foldl, memBit_zero, Bool.false_or]
  cases hb : memBit x b with
  | false =>
    simp only [Bool.false_and, List.any_eq_false]
    intro y hy
    by_cases hxy : x = y
    · subst hxy
      exact absurd (mem_maskElems.mp hy) (by rw [hb]; decide)
    · simp [hxy]
  | true =>
    cases ha : memBit x a with
    | true =>
      simp only [Bool.true_and, Bool.not_true, List.any_eq_false]
      intro y hy
      by_cases hxy : x = y
      · subst hxy; simp [ha]
      · simp [hxy]
    | false =>
      simp only [Bool.true_and, Bool.not_false, List.any_eq_true]
      exact ⟨x, mem_maskElems.mpr hb, by simp [ha]⟩

theorem subsetMask_sdiff_left (b a : Nat) : subsetMask (sdiffMask b a) b = true :=
  subsetMask_iff.mpr fun x hx => by
    rw [memBit_sdiffMask] at hx
    exact ((Bool.and_eq_true _ _).mp hx).1

theorem and_sdiffMask_right (b a : Nat) : (sdiffMask b a &&& a) = 0 := by
  apply mask_ext.mp
  intro x
  rw [memBit_and, memBit_sdiffMask, memBit_zero]
  cases memBit x b <;> cases memBit x a <;> rfl

theorem or_sdiffMask_of_subset {a b : Nat} (h : subsetMask a b = true) :
    (a ||| sdiffMask b a) = b := by
  apply mask_ext.mp
  intro x
  rw [memBit_or, memBit_sdiffMask]
  cases ha : memBit x a with
  | true => simp [subsetMask_iff.mp h x ha]
  | false => simp

theorem sdiffMask_and_sdiffMask (a b c : Nat) :
    sdiffMask a (b ||| c) = (sdiffMask a b &&& sdiffMask a c) := by
  apply mask_ext.mp
  intro x
  simp only [memBit_and, memBit_sdiffMask, memBit_or]
  cases memBit x a <;> cases memBit x b <;> cases memBit x c <;> rfl

/-! ## `unionAll` and `interAll` -/

def unionAll (F : Family) : Nat :=
  F.foldl (· ||| ·) 0

def interAll (base : Nat) (F : Family) : Nat :=
  F.foldl (· &&& ·) base

private theorem memBit_unionAll_foldl (F : Family) (acc x : Nat) :
    memBit x (F.foldl (· ||| ·) acc) = (memBit x acc || F.any (memBit x)) := by
  induction F generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih, memBit_or, Bool.or_assoc]

theorem memBit_unionAll (F : Family) (x : Nat) :
    memBit x (unionAll F) = F.any (memBit x) := by
  unfold unionAll
  rw [memBit_unionAll_foldl, memBit_zero, Bool.false_or]

theorem subset_unionAll {F : Family} {a : Nat} (ha : a ∈ F) :
    subsetMask a (unionAll F) = true := by
  rw [subsetMask_iff]
  intro x hxa
  rw [memBit_unionAll, List.any_eq_true]
  exact ⟨a, ha, hxa⟩

theorem unionAll_subset_iff {F : Family} {U : Nat} :
    subsetMask (unionAll F) U = true ↔ ∀ a ∈ F, subsetMask a U = true := by
  simp only [subsetMask_iff, memBit_unionAll, List.any_eq_true]
  constructor
  · intro h a ha x hxa
    exact h x ⟨a, ha, hxa⟩
  · rintro h x ⟨a, ha, hxa⟩
    exact h a ha x hxa

private theorem foldl_or_mem_of_unionClosed {F : Family} (huc : UnionClosed F)
    (G : Family) (acc : Nat) (hacc : acc ∈ F) (hG : ∀ a ∈ G, a ∈ F) :
    G.foldl (· ||| ·) acc ∈ F := by
  induction G generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (acc ||| a) (huc acc hacc a (hG a (by simp))) (fun b hb => hG b (by simp [hb]))

theorem unionAll_mem {F : Family} (hne : F ≠ []) (huc : UnionClosed F) :
    unionAll F ∈ F := by
  cases F with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    unfold unionAll
    simp only [List.foldl_cons, Nat.zero_or]
    exact foldl_or_mem_of_unionClosed huc t a (by simp) (fun b hb => by simp [hb])

private theorem memBit_interAll_foldl (F : Family) (acc x : Nat) :
    memBit x (F.foldl (· &&& ·) acc) = (memBit x acc && F.all (memBit x)) := by
  induction F generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.all_cons, ih, memBit_and, Bool.and_assoc]

theorem memBit_interAll (base : Nat) (F : Family) (x : Nat) :
    memBit x (interAll base F) = (memBit x base && F.all (memBit x)) :=
  memBit_interAll_foldl F base x

theorem interAll_subset {base : Nat} {F : Family} {a : Nat} (ha : a ∈ F) :
    subsetMask (interAll base F) a = true := by
  rw [subsetMask_iff]
  intro x hx
  rw [memBit_interAll, Bool.and_eq_true, List.all_eq_true] at hx
  exact hx.2 a ha

theorem interAll_subset_base (base : Nat) (F : Family) :
    subsetMask (interAll base F) base = true := by
  rw [subsetMask_iff]
  intro x hx
  rw [memBit_interAll, Bool.and_eq_true] at hx
  exact hx.1

theorem subset_interAll {base : Nat} {F : Family} {c : Nat}
    (hbase : subsetMask c base = true) (hF : ∀ a ∈ F, subsetMask c a = true) :
    subsetMask c (interAll base F) = true := by
  rw [subsetMask_iff]
  intro x hxc
  rw [memBit_interAll, Bool.and_eq_true, List.all_eq_true]
  exact ⟨subsetMask_iff.mp hbase x hxc, fun a ha => subsetMask_iff.mp (hF a ha) x hxc⟩

private theorem foldl_and_mem_of_interClosed {F : Family}
    (hic : ∀ a ∈ F, ∀ b ∈ F, (a &&& b) ∈ F)
    (G : Family) (acc : Nat) (hacc : acc ∈ F) (hG : ∀ a ∈ G, a ∈ F) :
    G.foldl (· &&& ·) acc ∈ F := by
  induction G generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (acc &&& a) (hic acc hacc a (hG a (by simp))) (fun b hb => hG b (by simp [hb]))

theorem interAll_mem {F : Family} (hne : F ≠ [])
    (hic : ∀ a ∈ F, ∀ b ∈ F, (a &&& b) ∈ F) :
    interAll (F.head hne) F ∈ F := by
  cases F with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    exact foldl_and_mem_of_interClosed hic (a :: t) a (by simp) (fun b hb => hb)

/-! ## Finite `Nodup` Counting, Injections, and Disjoint Packing -/

theorem filter_ne_length_lt {α : Type} [DecidableEq α] (B : List α) {a : α} (ha : a ∈ B) :
    (B.filter (· != a)).length + 1 ≤ B.length := by
  induction B with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have : (t.filter (· != x)).length ≤ t.length := List.length_filter_le _ _
      omega
    · have hne : (x != a) = true := by simp [hxa]
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with rfl | ht
        · exact False.elim (hxa rfl)
        · exact ht
      have := ih hat
      simp only [hne, ↓reduceIte, List.length_cons]
      omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {A B : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    have haB : a ∈ B := hsub a (by simp)
    have ht_sub : ∀ x ∈ t, x ∈ B.filter (· != a) := by
      intro x hx
      rw [List.mem_filter]
      refine ⟨hsub x (by simp [hx]), ?_⟩
      simp only [bne_iff_ne]
      intro heq; subst heq; exact hnd'.1 hx
    have hrec := ih hnd'.2 ht_sub
    have hflt := filter_ne_length_lt B haB
    simp only [List.length_cons]
    omega

theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] {A B : List α}
    (hndA : A.Nodup) (hndB : B.Nodup) (hiff : ∀ x, x ∈ A ↔ x ∈ B) :
    A.length = B.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset hndA (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset hndB (fun x hx => (hiff x).mpr hx))

theorem nodup_map_of_injOn {α β : Type} {f : α → β} {A : List α}
    (hnd : A.Nodup) (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    (A.map f).Nodup := by
  induction A with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd'.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hyt, hyeq⟩
    have heq : a = y := hinj a (by simp) y (by simp [hyt]) hyeq.symm
    subst heq
    exact hnd'.1 hyt

theorem card_le_of_injOn {α β : Type} [DecidableEq β]
    {A : List α} {B : List β} (f : α → β)
    (hnd : A.Nodup)
    (himg : ∀ x ∈ A, f x ∈ B)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.length ≤ B.length := by
  have hndm := nodup_map_of_injOn hnd hinj
  have hsub : ∀ z ∈ A.map f, z ∈ B := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact himg x hx
  have hle := nodup_length_le_of_subset hndm hsub
  simpa [List.length_map] using hle

theorem nodup_strict_filter_length_lt {α : Type} [DecidableEq α] (L : List α)
    (p : α → Bool) {x : α} (hx : x ∈ L) (hpx : p x = false) :
    (L.filter p).length + 1 ≤ L.length := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hax : a = x
    · subst hax
      simp [hpx]
      have := List.length_filter_le p t
      omega
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact False.elim (hax rfl)
        · exact ht
      have hrec := ih hxt
      cases p a <;> simp <;> omega

theorem eq_of_nodup_subset_length_eq {α : Type} [DecidableEq α] {A B : List α}
    (hndA : A.Nodup) (_hndB : B.Nodup) (hsub : ∀ x ∈ A, x ∈ B) (hlen : A.length = B.length) :
    ∀ x, x ∈ B → x ∈ A := by
  intro x hxB
  exact Classical.byContradiction fun hxA => by
    have hsub' : ∀ y ∈ A, y ∈ B.filter (· != x) := by
      intro y hyA
      rw [List.mem_filter]
      refine ⟨hsub y hyA, ?_⟩
      simp only [bne_iff_ne]
      intro heq; subst heq; exact hxA hyA
    have h1 := nodup_length_le_of_subset hndA hsub'
    have h2 := filter_ne_length_lt B hxB
    omega

theorem maskCard_le_of_subset {a b : Nat} (h : subsetMask a b = true) :
    maskCard a ≤ maskCard b := by
  unfold maskCard
  apply nodup_length_le_of_subset (maskElems_nodup a)
  intro x hx
  rw [mem_maskElems] at hx ⊢
  exact subsetMask_iff.mp h x hx

theorem maskCard_lt_of_strictSubset {a b : Nat} (h : strictSubsetMask a b = true) :
    maskCard a < maskCard b := by
  rw [strictSubsetMask_iff] at h
  have hne : ∃ x, memBit x b = true ∧ memBit x a = false :=
    Classical.byContradiction fun hnone => by
      have hall : ∀ x, memBit x b = true → memBit x a = true := by
        intro x hxb
        cases hxa : memBit x a with
        | true => rfl
        | false => exact False.elim (hnone ⟨x, hxb, hxa⟩)
      exact h.1 (subsetMask_antisymm h.2 (subsetMask_iff.mpr hall))
  rcases hne with ⟨x, hxb, hxa⟩
  have hsub' : ∀ y ∈ maskElems a, y ∈ (maskElems b).filter (fun z => z != x) := by
    intro y hy
    rw [mem_maskElems] at hy
    rw [List.mem_filter, mem_maskElems]
    refine ⟨subsetMask_iff.mp h.2 y hy, ?_⟩
    simp only [bne_iff_ne]
    intro heq; subst heq; rw [hxa] at hy; cases hy
  have h1 := nodup_length_le_of_subset (maskElems_nodup a) hsub'
  have h2 := nodup_strict_filter_length_lt (maskElems b) (fun z => z != x) (mem_maskElems.mpr hxb) (by simp)
  unfold maskCard
  omega

theorem eq_of_subset_of_maskCard_eq {a b : Nat}
    (hsub : subsetMask a b = true) (hcard : maskCard a = maskCard b) : a = b :=
  Classical.byContradiction fun hne => by
    have hst : strictSubsetMask a b = true := strictSubsetMask_iff.mpr ⟨hne, hsub⟩
    have hlt := maskCard_lt_of_strictSubset hst
    omega

theorem maskCard_zero : maskCard 0 = 0 := by
  simp [maskCard, maskElems]

theorem maskCard_pos_iff {a : Nat} : 0 < maskCard a ↔ a ≠ 0 := by
  constructor
  · intro h h0; subst h0; simp [maskCard_zero] at h
  · intro hne
    have hst : strictSubsetMask 0 a = true := strictSubsetMask_zero hne
    have hlt := maskCard_lt_of_strictSubset hst
    rw [maskCard_zero] at hlt
    exact hlt

theorem maskCard_one_shiftLeft (x : Nat) : maskCard (1 <<< x) = 1 := by
  unfold maskCard
  have hnd1 : ([x] : List Nat).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have h := nodup_length_eq_of_iff (maskElems_nodup (1 <<< x)) hnd1 (fun y => by
    rw [mem_maskElems, memBit_one_shiftLeft, beq_iff_eq, List.mem_singleton])
  simpa using h

theorem maskCard_or_disjoint {a b : Nat} (hdisj : (a &&& b) = 0) :
    maskCard (a ||| b) = maskCard a + maskCard b := by
  unfold maskCard
  have hiff : ∀ x, x ∈ maskElems (a ||| b) ↔ x ∈ maskElems a ++ maskElems b := by
    intro x
    rw [List.mem_append, mem_maskElems, mem_maskElems, mem_maskElems, memBit_or, Bool.or_eq_true]
  have hnd_app : (maskElems a ++ maskElems b).Nodup := by
    rw [List.nodup_append]
    refine ⟨maskElems_nodup a, maskElems_nodup b, ?_⟩
    intro x hxa y hyb heq
    subst heq
    rw [mem_maskElems] at hxa hyb
    have h0 := congrArg (memBit x) hdisj
    rw [memBit_and, hxa, hyb, memBit_zero] at h0
    cases h0
  have heq := nodup_length_eq_of_iff (maskElems_nodup (a ||| b)) hnd_app hiff
  simpa [List.length_append] using heq

theorem maskCard_sdiff {a b : Nat} (hsub : subsetMask a b = true) :
    maskCard (sdiffMask b a) + maskCard a = maskCard b := by
  have hd : (a &&& sdiffMask b a) = 0 := by
    apply mask_ext.mp
    intro x
    rw [memBit_and, memBit_sdiffMask, memBit_zero]
    cases memBit x a <;> cases memBit x b <;> rfl
  have hor := or_sdiffMask_of_subset hsub
  have hc := maskCard_or_disjoint hd
  rw [hor] at hc
  omega

theorem maskCard_sdiff_general (b a : Nat) :
    maskCard (sdiffMask b a) + maskCard (b &&& a) = maskCard b := by
  have hsub : subsetMask (b &&& a) b = true := subsetMask_and_left b a
  have heq : sdiffMask b (b &&& a) = sdiffMask b a := by
    apply mask_ext.mp
    intro x
    simp only [memBit_sdiffMask, memBit_and]
    cases memBit x b <;> cases memBit x a <;> rfl
  have hs := maskCard_sdiff hsub
  rwa [heq] at hs

theorem maskCard_or_sub_inter (a b : Nat) :
    maskCard (a ||| b) + maskCard (a &&& b) = maskCard a + maskCard b := by
  have hsub : subsetMask b (a ||| b) = true := subsetMask_or_right a b
  have hs := maskCard_sdiff hsub
  have heq : sdiffMask (a ||| b) b = sdiffMask a (a &&& b) := by
    apply mask_ext.mp
    intro x
    simp only [memBit_sdiffMask, memBit_or, memBit_and]
    cases memBit x a <;> cases memBit x b <;> rfl
  have hsub2 : subsetMask (a &&& b) a = true := subsetMask_and_left a b
  have hs2 := maskCard_sdiff hsub2
  rw [heq] at hs
  omega

theorem disjoint_masks_of_nodup_pairwise {L : List Nat}
    (hpw : L.Pairwise (fun d1 d2 => (d1 &&& d2) = 0)) :
    ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a &&& b) = 0 := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hpw' := List.pairwise_cons.mp hpw
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
    · exact False.elim (hne rfl)
    · exact hpw'.1 b hbt
    · rw [Nat.and_comm]; exact hpw'.1 a hat
    · exact ih hpw'.2 a hat b hbt hne

theorem pairwise_disjoint_of_all_disjoint {L : List Nat}
    (hall : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a &&& b) = 0) (hnd : L.Nodup) :
    L.Pairwise (fun d1 d2 => (d1 &&& d2) = 0) := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro y hy
      have hne : x ≠ y := fun heq => hnd'.1 (heq ▸ hy)
      exact hall x (by simp) y (by simp [hy]) hne
    · exact ih (fun a ha b hb => hall a (by simp [ha]) b (by simp [hb])) hnd'.2

theorem pairwise_disjoint_masks_le (L : List Nat) (M : Nat)
    (hnd : L.Nodup)
    (hne0 : ∀ d ∈ L, d ≠ 0)
    (hsub : ∀ d ∈ L, subsetMask d M = true)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a &&& b) = 0) :
    L.length ≤ maskCard M := by
  let f : Nat → Nat := fun d => (maskElems d).headD 0
  have himg : ∀ d ∈ L, f d ∈ maskElems M := by
    intro d hd
    have hpos := maskCard_pos_iff.mpr (hne0 d hd)
    cases hL : maskElems d with
    | nil => unfold maskCard at hpos; rw [hL] at hpos; simp at hpos
    | cons x _ =>
      have hx : x ∈ maskElems d := by rw [hL]; simp
      have hxd : memBit x d = true := mem_maskElems.mp hx
      have hxM : memBit x M = true := subsetMask_iff.mp (hsub d hd) x hxd
      dsimp only [f]
      rw [hL]
      exact mem_maskElems.mpr hxM
  have hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b := by
    intro a ha b hb heqf
    exact Classical.byContradiction fun hne => by
      have hfmem : ∀ d ∈ L, f d ∈ maskElems d := by
        intro d hd
        have hpos := maskCard_pos_iff.mpr (hne0 d hd)
        cases hL : maskElems d with
        | nil => unfold maskCard at hpos; rw [hL] at hpos; simp at hpos
        | cons x _ => dsimp only [f]; rw [hL]; simp
      have hfa := mem_maskElems.mp (hfmem a ha)
      have hfb := mem_maskElems.mp (hfmem b hb)
      rw [← heqf] at hfb
      have h0 := congrArg (memBit (f a)) (hdisj a ha b hb hne)
      rw [memBit_and, hfa, hfb, memBit_zero] at h0
      cases h0
  exact card_le_of_injOn f hnd himg hinj

theorem pairwise_disjoint_masks_sum_le (L : List Nat) (M : Nat)
    (hnd : L.Nodup)
    (hsub : ∀ d ∈ L, subsetMask d M = true)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a &&& b) = 0) :
    (L.map maskCard).sum ≤ maskCard M := by
  induction L generalizing M with
  | nil => simp
  | cons d t ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hdM := hsub d (by simp)
    have ht_sub : ∀ e ∈ t, subsetMask e (sdiffMask M d) = true := by
      intro e he
      rw [subsetMask_iff]
      intro x hxe
      rw [memBit_sdiffMask, Bool.and_eq_true]
      refine ⟨subsetMask_iff.mp (hsub e (by simp [he])) x hxe, ?_⟩
      cases hxd : memBit x d with
      | false => rfl
      | true =>
        have hne : d ≠ e := fun heq => hnd'.1 (heq ▸ he)
        have h0 := congrArg (memBit x) (hdisj d (by simp) e (by simp [he]) hne)
        rw [memBit_and, hxd, hxe, memBit_zero] at h0
        cases h0
    have hrec := ih (sdiffMask M d) hnd'.2 ht_sub
      (fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb]))
    have hs := maskCard_sdiff hdM
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem list_sum_maskCard_ge_length (L : List Nat) (h1 : ∀ d ∈ L, 1 ≤ maskCard d) :
    L.length ≤ (L.map maskCard).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha1 := h1 a (by simp)
    have ht := ih (fun d hd => h1 d (by simp [hd]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem all_maskCard_eq_one_of_disjoint_sum_eq {L : List Nat} {M : Nat}
    (hne0 : ∀ d ∈ L, d ≠ 0) (hfull : L.length = maskCard M)
    (hsum : (L.map maskCard).sum ≤ maskCard M) :
    ∀ d ∈ L, maskCard d = 1 := by
  have hge1 : ∀ d ∈ L, 1 ≤ maskCard d := fun d hd => maskCard_pos_iff.mpr (hne0 d hd)
  have hsum_ge := list_sum_maskCard_ge_length L hge1
  have hsum_eq : (L.map maskCard).sum = L.length := by omega
  clear hfull hsum hsum_ge
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum_eq
    have ha1 := hge1 a (by simp)
    have ht_ge := list_sum_maskCard_ge_length t (fun x hx => hge1 x (by simp [hx]))
    have ha_eq : maskCard a = 1 := by omega
    have ht_eq : (t.map maskCard).sum = t.length := by omega
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hdt
    · exact ha_eq
    · exact ih (fun x hx => hne0 x (by simp [hx])) (fun x hx => hge1 x (by simp [hx])) ht_eq d hdt

/-! ## Bipartite Disjoint-Footprint Lemma (for `N20(a)`) -/

theorem bipartite_disjoint_edges_lb (Ds Es : List Nat) (U' : Nat)
    (hndD : Ds.Nodup) (hndE : Es.Nodup)
    (hD0 : ∀ d ∈ Ds, d ≠ 0) (hE0 : ∀ e ∈ Es, e ≠ 0)
    (hDU : ∀ d ∈ Ds, subsetMask d U' = true)
    (hEU : ∀ e ∈ Es, subsetMask e U' = true)
    (hdisjD : ∀ d1 ∈ Ds, ∀ d2 ∈ Ds, d1 ≠ d2 → (d1 &&& d2) = 0)
    (hdisjE : ∀ e1 ∈ Es, ∀ e2 ∈ Es, e1 ≠ e2 → (e1 &&& e2) = 0) :
    (Ds.map (fun d => (Es.filter (fun e => (d &&& e) != 0)).length)).sum + maskCard U' ≥
      Ds.length + Es.length := by
  induction Ds generalizing Es U' with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add]
    have hle := pairwise_disjoint_masks_le Es U' hndE hE0 hEU hdisjE
    omega
  | cons d rest ih =>
    have hndD' := List.nodup_cons.mp hndD
    have hdU := hDU d (by simp)
    by_cases hhit : (Es.filter (fun e => (d &&& e) != 0)).length ≥ 1
    · have hrec := ih Es U' hndD'.2 hndE
        (fun x hx => hD0 x (by simp [hx])) hE0
        (fun x hx => hDU x (by simp [hx])) hEU
        (fun a ha b hb => hdisjD a (by simp [ha]) b (by simp [hb])) hdisjE
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · have hzero : ∀ e ∈ Es, (d &&& e) = 0 := by
        intro e he
        exact Classical.byContradiction fun hnz => by
          have hmem : e ∈ Es.filter (fun e => (d &&& e) != 0) :=
            List.mem_filter.mpr ⟨he, by simp [hnz]⟩
          have hpos : (Es.filter (fun e => (d &&& e) != 0)).length ≥ 1 :=
            List.length_pos_of_mem hmem
          exact hhit hpos
      let U'' := sdiffMask U' d
      have hcardU : maskCard U'' + maskCard d = maskCard U' := maskCard_sdiff hdU
      have hdpos : 1 ≤ maskCard d := maskCard_pos_iff.mpr (hD0 d (by simp))
      have hrestU : ∀ x ∈ rest, subsetMask x U'' = true := by
        intro x hx
        rw [subsetMask_iff]
        intro y hyx
        rw [memBit_sdiffMask, Bool.and_eq_true]
        refine ⟨subsetMask_iff.mp (hDU x (by simp [hx])) y hyx, ?_⟩
        cases hyd : memBit y d with
        | false => rfl
        | true =>
          have hne : d ≠ x := fun heq => hndD'.1 (heq ▸ hx)
          have h0 := congrArg (memBit y) (hdisjD d (by simp) x (by simp [hx]) hne)
          rw [memBit_and, hyd, hyx, memBit_zero] at h0
          cases h0
      have hEsU : ∀ e ∈ Es, subsetMask e U'' = true := by
        intro e he
        rw [subsetMask_iff]
        intro y hye
        rw [memBit_sdiffMask, Bool.and_eq_true]
        refine ⟨subsetMask_iff.mp (hEU e he) y hye, ?_⟩
        cases hyd : memBit y d with
        | false => rfl
        | true =>
          have h0 := congrArg (memBit y) (hzero e he)
          rw [memBit_and, hyd, hye, memBit_zero] at h0
          cases h0
      have hrec := ih Es U'' hndD'.2 hndE
        (fun x hx => hD0 x (by simp [hx])) hE0 hrestU hEsU
        (fun a ha b hb => hdisjD a (by simp [ha]) b (by simp [hb])) hdisjE
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-! ## Double Counting, Partition Sums, and Discrete Cauchy-Schwarz -/

theorem list_sum_map_le {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

theorem list_sum_map_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_map_const {α : Type} (L : List α) (c : Int) :
    (L.map (fun _ => c)).sum = (L.length : Int) * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [this]
    grind

theorem double_count_bool (A B : List Nat) (P : Nat → Nat → Bool) :
    (A.map (fun a => ((B.filter (fun b => P a b)).length : Int))).sum =
      (B.map (fun b => ((A.filter (fun a => P a b)).length : Int))).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    have : (B.map (fun _ => (0 : Int))).sum = 0 := by
      rw [list_sum_map_const]; omega
    exact this.symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hstep : (B.map (fun b => (((a :: t).filter (fun x => P x b)).length : Int))).sum =
        ((B.filter (fun b => P a b)).length : Int) +
        (B.map (fun b => ((t.filter (fun x => P x b)).length : Int))).sum := by
      clear ih
      induction B with
      | nil => simp
      | cons b bt ihb =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.filter_cons, List.filter_cons]
        by_cases hpa : P a b
        · simp only [hpa, ↓reduceIte, List.length_cons]
          omega
        · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
          omega
    rw [hstep, ih]

theorem filter_partition_length_sum {α β : Type}
    (L : List α) (keys : List β) (f : α → β) [DecidableEq β]
    (hcov : ∀ a ∈ L, f a ∈ keys) (hnd : keys.Nodup) :
    (keys.map (fun k => (L.filter (fun a => decide (f a = k))).length)).sum = L.length := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    clear hcov hnd
    induction keys with
    | nil => simp
    | cons k kt ihk => simp [ihk]
  | cons a t ih =>
    have hrec := ih (fun x hx => hcov x (by simp [hx]))
    have ha_k : f a ∈ keys := hcov a (by simp)
    have hadd : ∀ ks : List β, ks.Nodup → f a ∈ ks →
        (ks.map (fun k => ((a :: t).filter (fun x => decide (f x = k))).length)).sum =
        (ks.map (fun k => (t.filter (fun x => decide (f x = k))).length)).sum + 1 := by
      intro ks hndK hmem
      induction ks with
      | nil => simp at hmem
      | cons k kt ihk =>
        have hndK' := List.nodup_cons.mp hndK
        simp only [List.map_cons, List.sum_cons]
        rw [List.filter_cons]
        by_cases heq : f a = k
        · have hnot : f a ∉ kt := fun hm => hndK'.1 (heq ▸ hm)
          have hkt_same : kt.map (fun q => ((a :: t).filter (fun x => decide (f x = q))).length) =
              kt.map (fun q => (t.filter (fun x => decide (f x = q))).length) := by
            apply List.map_congr_left
            intro q hq
            have hne : f a ≠ q := fun e => hnot (e ▸ hq)
            rw [List.filter_cons]
            simp [hne]
          rw [hkt_same]
          simp only [heq, decide_true, ↓reduceIte, List.length_cons]
          omega
        · have hmemt : f a ∈ kt := by
            rcases List.mem_cons.mp hmem with h1 | h2
            · exact False.elim (heq h1)
            · exact h2
          have ihk' := ihk hndK'.2 hmemt
          simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
    rw [hadd keys hnd ha_k, hrec]
    simp

private theorem int_sq_nonneg_sm (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    rw [show x * x = (-x) * (-x) from by grind]
    exact Int.mul_nonneg hneg hneg

theorem cauchy_schwarz_list_int (xs : List Int) :
    xs.sum * xs.sum ≤ (xs.length : Int) * (xs.map (fun x => x * x)).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hm : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [hm]
    cases t with
    | nil =>
      simp only [List.length_nil, Int.ofNat_zero, List.sum_nil, List.map_nil]
      grind
    | cons b s =>
      have hlen : ((b :: s).length : Int) ≥ 1 := by simp; omega
      have hnonneg_sq := int_sq_nonneg_sm (((b :: s).length : Int) * a - (b :: s).sum)
      have hid2 :
          ((b :: s).length : Int) * ((((b :: s).length : Int) + 1) * (a * a + ((b :: s).map (fun x => x * x)).sum) -
            (a + (b :: s).sum) * (a + (b :: s).sum)) =
          (((b :: s).length : Int) + 1) * (((b :: s).length : Int) * ((b :: s).map (fun x => x * x)).sum - (b :: s).sum * (b :: s).sum) +
          (((b :: s).length : Int) * a - (b :: s).sum) * (((b :: s).length : Int) * a - (b :: s).sum) := by grind
      have hrhs : ((b :: s).length : Int) * ((((b :: s).length : Int) + 1) * (a * a + ((b :: s).map (fun x => x * x)).sum) -
          (a + (b :: s).sum) * (a + (b :: s).sum)) ≥ 0 := by
        have h1 := Int.mul_nonneg (by omega : ((b :: s).length : Int) + 1 ≥ 0)
          (by omega : ((b :: s).length : Int) * ((b :: s).map (fun x => x * x)).sum - (b :: s).sum * (b :: s).sum ≥ 0)
        omega
      exact Classical.byContradiction fun hlt => by
        have hneg1 : (((b :: s).length : Int) + 1) * (a * a + ((b :: s).map (fun x => x * x)).sum) -
            (a + (b :: s).sum) * (a + (b :: s).sum) ≤ -1 := by omega
        have hneg2 := Int.mul_le_mul_of_nonneg_left hneg1 (by omega : ((b :: s).length : Int) ≥ 0)
        omega

/-! ## Sorting by Key (for Hu Staircase and Frequency-Ordered Prefix Induction) -/

def insertByKey {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | h :: t => if le x h then x :: h :: t else h :: insertByKey le x t

def sortByKey {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | h :: t => insertByKey le h (sortByKey le t)

theorem mem_insertByKey {α : Type} (le : α → α → Bool) (x : α) (L : List α) (y : α) :
    y ∈ insertByKey le x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertByKey]
  | cons h t ih =>
    simp only [insertByKey]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h1 => h1.elim (fun ha => Or.inr (Or.inl ha))
          (fun hb => hb.elim Or.inl (fun hc => Or.inr (Or.inr hc))),
        fun h1 => h1.elim (fun ha => Or.inr (Or.inl ha))
          (fun hb => hb.elim Or.inl (fun hc => Or.inr (Or.inr hc)))⟩

theorem mem_sortByKey {α : Type} (le : α → α → Bool) (L : List α) (y : α) :
    y ∈ sortByKey le L ↔ y ∈ L := by
  induction L with
  | nil => simp [sortByKey]
  | cons h t ih =>
    simp only [sortByKey, mem_insertByKey, List.mem_cons, ih]

theorem nodup_insertByKey {α : Type} (le : α → α → Bool) {x : α} {L : List α}
    (hx : x ∉ L) (hnd : L.Nodup) : (insertByKey le x L).Nodup := by
  induction L with
  | nil => simp [insertByKey]
  | cons h t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [insertByKey]
    split
    · exact List.nodup_cons.mpr ⟨hx, hnd⟩
    · rw [List.nodup_cons]
      refine ⟨?_, ih (fun hxt => hx (by simp [hxt])) hnd'.2⟩
      rw [mem_insertByKey]
      rintro (rfl | hht)
      · exact hx (by simp)
      · exact hnd'.1 hht

theorem nodup_sortByKey {α : Type} (le : α → α → Bool) {L : List α} (hnd : L.Nodup) :
    (sortByKey le L).Nodup := by
  induction L with
  | nil => simp [sortByKey]
  | cons h t ih =>
    have hnd' := List.nodup_cons.mp hnd
    apply nodup_insertByKey
    · rw [mem_sortByKey]; exact hnd'.1
    · exact ih hnd'.2

theorem pairwise_insertByKey {α : Type} (le : α → α → Bool)
    (htot : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    {x : α} {L : List α} (hpw : L.Pairwise (fun a b => le a b = true)) :
    (insertByKey le x L).Pairwise (fun a b => le a b = true) := by
  induction L with
  | nil => simp [insertByKey]
  | cons h t ih =>
    have hpw' := List.pairwise_cons.mp hpw
    simp only [insertByKey]
    by_cases hle : le x h = true
    · simp only [hle, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, hpw'.1, hpw'.2⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact hle
      · exact htrans x h y hle (hpw'.1 y hyt)
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      have hge : le h x = true := by
        rcases htot x h with h1 | h2
        · exact False.elim (hle h1)
        · exact h2
      refine ⟨?_, ih hpw'.2⟩
      intro y hy
      rw [mem_insertByKey] at hy
      rcases hy with rfl | hyt
      · exact hge
      · exact hpw'.1 y hyt

theorem pairwise_sortByKey {α : Type} (le : α → α → Bool)
    (htot : ∀ a b : α, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : α, le a b = true → le b c = true → le a c = true)
    (L : List α) :
    (sortByKey le L).Pairwise (fun a b => le a b = true) := by
  induction L with
  | nil => simp [sortByKey]
  | cons h t ih =>
    exact pairwise_insertByKey le htot htrans ih

/-! ## Coordinate Relabeling Isomorphism (`relabelMask` / `relabelFamily`) -/

def relabelMask (coords : List Nat) (a : Nat) : Nat :=
  (List.range coords.length).foldl
    (fun acc i => if memBit (coords.getD i 0) a then acc ||| (1 <<< i) else acc) 0

private theorem memBit_relabelMask_foldl (coords : List Nat) (idxs : List Nat)
    (acc a j : Nat) :
    memBit j (idxs.foldl (fun acc i =>
      if memBit (coords.getD i 0) a then acc ||| (1 <<< i) else acc) acc) =
    (memBit j acc || idxs.any (fun i => decide (j = i) && memBit (coords.getD i 0) a)) := by
  induction idxs generalizing acc with
  | nil => simp
  | cons i t ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hbit : memBit (coords.getD i 0) a = true
    · simp only [hbit, ↓reduceIte, memBit_or, memBit_one_shiftLeft, Bool.and_true]
      cases memBit j acc <;> by_cases hji : j = i <;> simp [hji]
    · have hbf : memBit (coords.getD i 0) a = false := Bool.eq_false_iff.mpr hbit
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]

theorem memBit_relabelMask (coords : List Nat) (a j : Nat) :
    memBit j (relabelMask coords a) =
      if j < coords.length then memBit (coords.getD j 0) a else false := by
  unfold relabelMask
  rw [memBit_relabelMask_foldl, memBit_zero, Bool.false_or]
  by_cases hj : j < coords.length
  · simp only [hj, ↓reduceIte]
    cases hbit : memBit (coords.getD j 0) a with
    | true =>
      rw [List.any_eq_true]
      exact ⟨j, List.mem_range.mpr hj, by simp only [decide_true, hbit, Bool.and_true]⟩
    | false =>
      rw [List.any_eq_false]
      intro i _
      by_cases hji : j = i
      · subst hji; simp only [decide_true, hbit, Bool.and_false]; exact Bool.false_ne_true
      · simp only [decide_eq_false hji, Bool.false_and]; exact Bool.false_ne_true
  · simp only [hj, ↓reduceIte, List.any_eq_false]
    intro i hi
    rw [List.mem_range] at hi
    have hne : j ≠ i := by omega
    simp only [decide_eq_false hne, Bool.false_and]
    exact Bool.false_ne_true

theorem memBit_relabelMask_lt {coords : List Nat} {a j : Nat} (hj : j < coords.length) :
    memBit j (relabelMask coords a) = memBit (coords.getD j 0) a := by
  rw [memBit_relabelMask]
  split
  · rfl
  · contradiction

theorem memBit_relabelMask_ge {coords : List Nat} {a j : Nat} (hj : coords.length ≤ j) :
    memBit j (relabelMask coords a) = false := by
  rw [memBit_relabelMask]
  split
  · omega
  · rfl

theorem relabelMask_or (coords : List Nat) (a b : Nat) :
    relabelMask coords (a ||| b) = (relabelMask coords a ||| relabelMask coords b) := by
  apply mask_ext.mp
  intro j
  rw [memBit_or, memBit_relabelMask, memBit_relabelMask, memBit_relabelMask]
  by_cases hj : j < coords.length
  · simp [hj, memBit_or]
  · simp [hj]

theorem relabelMask_and (coords : List Nat) (a b : Nat) :
    relabelMask coords (a &&& b) = (relabelMask coords a &&& relabelMask coords b) := by
  apply mask_ext.mp
  intro j
  rw [memBit_and, memBit_relabelMask, memBit_relabelMask, memBit_relabelMask]
  by_cases hj : j < coords.length
  · simp [hj, memBit_and]
  · simp [hj]

theorem relabelMask_zero (coords : List Nat) : relabelMask coords 0 = 0 := by
  apply mask_ext.mp
  intro j
  rw [memBit_relabelMask, memBit_zero]
  split <;> simp [memBit_zero]

theorem subsetMask_relabelMask {coords : List Nat} {U a b : Nat}
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (haU : subsetMask a U = true) :
    subsetMask (relabelMask coords a) (relabelMask coords b) = true ↔ subsetMask a b = true := by
  simp only [subsetMask_iff, memBit_relabelMask]
  constructor
  · intro h x hxa
    have hxU := subsetMask_iff.mp haU x hxa
    obtain ⟨i, hi, hic⟩ := hcov x hxU
    have hi' := h i
    simp only [hi, ↓reduceIte] at hi'
    rw [hic] at hi'
    exact hi' hxa
  · intro h j
    split
    · intro hja; exact h _ hja
    · intro hf; cases hf

theorem relabelMask_inj {coords : List Nat} {U : Nat}
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    {a b : Nat} (haU : subsetMask a U = true) (hbU : subsetMask b U = true)
    (heq : relabelMask coords a = relabelMask coords b) : a = b := by
  have h1 : subsetMask (relabelMask coords a) (relabelMask coords b) = true := by rw [heq]; exact subsetMask_refl _
  have h2 : subsetMask (relabelMask coords b) (relabelMask coords a) = true := by rw [heq]; exact subsetMask_refl _
  exact subsetMask_antisymm ((subsetMask_relabelMask hcov haU).mp h1) ((subsetMask_relabelMask hcov hbU).mp h2)

theorem strictSubsetMask_relabelMask {coords : List Nat} {U a b : Nat}
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (haU : subsetMask a U = true) (hbU : subsetMask b U = true) :
    strictSubsetMask (relabelMask coords a) (relabelMask coords b) = true ↔ strictSubsetMask a b = true := by
  rw [strictSubsetMask_iff, strictSubsetMask_iff, subsetMask_relabelMask hcov haU]
  constructor
  · rintro ⟨hne, hsub⟩
    exact ⟨fun heq => hne (congrArg (relabelMask coords) heq), hsub⟩
  · rintro ⟨hne, hsub⟩
    exact ⟨fun heq => hne (relabelMask_inj hcov haU hbU heq), hsub⟩

def relabelFamily (coords : List Nat) (F : Family) : Family :=
  F.map (relabelMask coords)

theorem relabelFamily_nodup {coords : List Nat} {U : Nat} {F : Family}
    (hnd : F.Nodup)
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (hsub : ∀ a ∈ F, subsetMask a U = true) :
    (relabelFamily coords F).Nodup :=
  nodup_map_of_injOn hnd fun a ha b hb heq =>
    relabelMask_inj hcov (hsub a ha) (hsub b hb) heq

theorem relabelFamily_emptySetFree {coords : List Nat} {U : Nat} {F : Family}
    (hno : EmptySetFree F)
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (hsub : ∀ a ∈ F, subsetMask a U = true) :
    EmptySetFree (relabelFamily coords F) := by
  intro h0
  rw [relabelFamily, List.mem_map] at h0
  rcases h0 with ⟨a, ha, heq⟩
  have hzero : relabelMask coords 0 = 0 := relabelMask_zero coords
  have ha0 : a = 0 := relabelMask_inj hcov (hsub a ha)
    (subsetMask_iff.mpr fun _ hf => by rw [memBit_zero] at hf; cases hf) (heq.trans hzero.symm)
  subst ha0
  exact hno ha

theorem relabelFamily_unionClosed {coords : List Nat} {F : Family}
    (huc : UnionClosed F) :
    UnionClosed (relabelFamily coords F) := by
  intro a ha b hb
  rw [relabelFamily, List.mem_map] at ha hb ⊢
  rcases ha with ⟨a0, ha0, rfl⟩
  rcases hb with ⟨b0, hb0, rfl⟩
  exact ⟨a0 ||| b0, huc a0 ha0 b0 hb0, relabelMask_or coords a0 b0⟩

theorem relabelFamily_height {coords : List Nat} {U : Nat} {F : Family} {h : Nat}
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (hsub : ∀ a ∈ F, subsetMask a U = true)
    (hH : HeightAtMost F h) :
    HeightAtMost (relabelFamily coords F) h := by
  intro c hc hchain
  have hex : ∀ c : List Nat, (∀ x ∈ c, x ∈ relabelFamily coords F) → StrictChain c →
      ∃ c0 : List Nat, c0.map (relabelMask coords) = c ∧ (∀ y ∈ c0, y ∈ F) ∧ StrictChain c0 := by
    intro c hc hch
    induction hch with
    | nil => exact ⟨[], rfl, (fun _ hy => nomatch hy), StrictChain.nil⟩
    | singleton a =>
      have ha := hc a (by simp)
      rw [relabelFamily, List.mem_map] at ha
      rcases ha with ⟨a0, ha0, rfl⟩
      exact ⟨[a0], rfl, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact ha0,
        StrictChain.singleton a0⟩
    | @cons a b t hab hbt ih =>
      obtain ⟨c0, hmap, hc0, hch0⟩ := ih (fun x hx => hc x (by simp [hx]))
      have ha := hc a (by simp)
      rw [relabelFamily, List.mem_map] at ha
      rcases ha with ⟨a0, ha0, rfl⟩
      cases c0 with
      | nil => simp at hmap
      | cons b0 c0t =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        have hb0 : b0 ∈ F := hc0 b0 (by simp)
        have hst0 : strictSubsetMask a0 b0 = true := by
          rw [← hmap.1] at hab
          exact (strictSubsetMask_relabelMask hcov (hsub a0 ha0) (hsub b0 hb0)).mp hab
        refine ⟨a0 :: b0 :: c0t, ?_, ?_, StrictChain.cons hst0 hch0⟩
        · simp [hmap.1, hmap.2]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact ha0
          · exact hc0 y hyt
  obtain ⟨c0, hmap, hc0, hch0⟩ := hex c hc hchain
  have hlen : c0.length = c.length := by rw [← hmap, List.length_map]
  rw [← hlen]
  exact hH c0 hc0 hch0

theorem relabelFamily_freq {coords : List Nat} {F : Family} {i : Nat} (hi : i < coords.length) :
    freq (relabelFamily coords F) i = freq F (coords.getD i 0) := by
  unfold freq relabelFamily
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro a _
  simp [Function.comp, memBit_relabelMask_lt hi]

theorem relabelFamily_freq_ge {coords : List Nat} {F : Family} {i : Nat} (hi : coords.length ≤ i) :
    freq (relabelFamily coords F) i = 0 := by
  unfold freq relabelFamily
  rw [List.filter_map, List.length_map]
  have hf : F.filter (memBit i ∘ relabelMask coords) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _
    simp [Function.comp, memBit_relabelMask_ge hi]
  rw [hf, List.length_nil]

theorem relabelFamily_strictMajority {coords : List Nat} {U : Nat} {F : Family}
    (hcov : ∀ x, memBit x U = true → ∃ i < coords.length, coords.getD i 0 = x)
    (hsub : ∀ a ∈ F, subsetMask a U = true)
    (_hcr : ∀ x ∈ coords, memBit x U = true) :
    HasStrictMajority (relabelFamily coords F) ↔ HasStrictMajority F := by
  unfold HasStrictMajority relabelFamily
  rw [List.length_map]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hilt : i < coords.length
    · refine ⟨coords.getD i 0, ?_⟩
      rwa [← relabelFamily_freq hilt]
    · have h0 := relabelFamily_freq_ge (F := F) (by omega : coords.length ≤ i)
      unfold relabelFamily at h0
      rw [h0] at hi
      omega
  · rintro ⟨x, hx⟩
    by_cases hxU : memBit x U = true
    · obtain ⟨i, hi, hic⟩ := hcov x hxU
      refine ⟨i, ?_⟩
      have hfr := relabelFamily_freq (F := F) hi
      unfold relabelFamily at hfr
      rw [hfr, hic]
      exact hx
    · have hf0 : freq F x = 0 := by
        unfold freq
        have hf : F.filter (fun a => memBit x a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          exact Classical.byContradiction fun hxa => by
            cases hbit : memBit x a with
            | false => apply hxa; simp [hbit]
            | true => exact hxU (subsetMask_iff.mp (hsub a ha) x hbit)
        rw [hf, List.length_nil]
      rw [hf0] at hx
      omega

theorem relabelFamily_unionAll {coords : List Nat} {F : Family} :
    unionAll (relabelFamily coords F) = relabelMask coords (unionAll F) := by
  apply mask_ext.mp
  intro j
  rw [memBit_unionAll, memBit_relabelMask]
  by_cases hj : j < coords.length
  · simp only [hj, ↓reduceIte, memBit_unionAll, relabelFamily, List.any_map]
    congr 1
    funext a
    simp [Function.comp, memBit_relabelMask_lt hj]
  · simp only [hj, ↓reduceIte, relabelFamily, List.any_map, List.any_eq_false]
    intro a _
    simp [Function.comp, memBit_relabelMask_ge (by omega : coords.length ≤ j)]

end FranklHeight5
