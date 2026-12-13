/- Zero-dependency Lean 4 foundations for:
   - Empty-set-free height-5 -> height-6 with bottom element (Corollary 1.2)
   - Join-irreducible deletion & self-contained Lemma 2.2 (rho_c >= 3) -/

namespace FranklHeight5

abbrev Family := List Nat

def memBit (x m : Nat) : Bool := m.testBit x

def subsetMask (a b : Nat) : Bool := (a &&& b) == a

def strictSubsetMask (a b : Nat) : Bool := a != b && subsetMask a b

def EmptySetFree (F : Family) : Prop := 0 ∉ F

def UnionClosed (F : Family) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, (a ||| b) ∈ F

inductive StrictChain : List Nat → Prop where
  | nil : StrictChain []
  | singleton (a : Nat) : StrictChain [a]
  | cons {a b : Nat} {t : List Nat} :
      strictSubsetMask a b = true → StrictChain (b :: t) → StrictChain (a :: b :: t)

def HeightAtMost (F : Family) (h : Nat) : Prop :=
  ∀ c : List Nat, (∀ a ∈ c, a ∈ F) → StrictChain c → c.length ≤ h

def freq (F : Family) (x : Nat) : Nat :=
  (F.filter (fun a => memBit x a)).length

def HasStrictMajority (F : Family) : Prop :=
  ∃ x : Nat, F.length < 2 * freq F x

def HasMajority (F : Family) : Prop :=
  ∃ x : Nat, F.length ≤ 2 * freq F x

def JoinIrreducible (F : Family) (j : Nat) : Prop :=
  j ∈ F ∧ ∀ a ∈ F, ∀ b ∈ F, (a ||| b) = j → a = j ∨ b = j

theorem strictSubsetMask_zero {a : Nat} (hne : a ≠ 0) :
    strictSubsetMask 0 a = true := by
  simp [strictSubsetMask, subsetMask, hne.symm]

theorem memBit_of_subsetMask {x K j : Nat}
    (hsub : subsetMask K j = true) (hx : memBit x K = true) :
    memBit x j = true := by
  have heq : (K &&& j) = K := by simpa [subsetMask] using hsub
  have h1 : (K &&& j).testBit x = K.testBit x := congrArg (fun m => m.testBit x) heq
  have h2 : K.testBit x = true := hx
  rw [Nat.testBit_and, h2, Bool.true_and] at h1
  exact h1

theorem height_mono {F G : Family} {h : Nat}
    (hsub : ∀ x ∈ G, x ∈ F) (hF : HeightAtMost F h) : HeightAtMost G h := by
  intro c hc hchain
  exact hF c (fun x hx => hsub x (hc x hx)) hchain

theorem length_filter_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp [List.filter_cons]
    cases p a <;> simp <;> omega

theorem length_erase_add_one {L : List Nat} {x : Nat} (hx : x ∈ L) :
    (L.erase x).length + 1 = L.length := by
  have hlen : (L.erase x).length = L.length - 1 := List.length_erase_of_mem hx
  have hpos : 0 < L.length := List.length_pos_of_mem hx
  omega

theorem mem_erase_iff_of_nodup {L : List Nat} (hnd : L.Nodup) {a j : Nat} :
    a ∈ L.erase j ↔ a ≠ j ∧ a ∈ L := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxj : x = j
    · subst hxj
      simp only [List.erase_cons_head]
      constructor
      · intro ha
        refine ⟨?_, List.mem_cons_of_mem x ha⟩
        intro heq
        subst heq
        exact hnd'.1 ha
      · rintro ⟨hne, ha⟩
        rcases List.mem_cons.mp ha with rfl | hat
        · exact False.elim (hne rfl)
        · exact hat
    · have hne : (x == j) = false := beq_false_of_ne hxj
      have herase : (x :: t).erase j = x :: t.erase j := by simp [hne]
      rw [herase]
      simp only [List.mem_cons]
      have iht := ih hnd'.2
      constructor
      · intro ha
        rcases ha with rfl | hat
        · exact ⟨hxj, Or.inl rfl⟩
        · have ht := iht.mp hat
          exact ⟨ht.1, Or.inr ht.2⟩
      · rintro ⟨hne', rfl | hat⟩
        · exact Or.inl rfl
        · exact Or.inr (iht.mpr ⟨hne', hat⟩)

theorem cor_height6_with_bottom_prep (A : Family) (hnd : A.Nodup)
    (h0 : 0 ∈ A) (hA : HeightAtMost A 6) :
    let F := A.filter (fun m => m != 0)
    EmptySetFree F ∧ F.length + 1 = A.length ∧ HeightAtMost F 5 ∧
      (∀ x : Nat, freq F x = freq A x) := by
  intro F
  have hno : EmptySetFree F := by
    intro h0F
    have := (List.mem_filter.mp h0F).2
    simp at this
  have hlen : F.length + 1 = A.length := by
    have hsplit := length_filter_add_not A (fun m => m != 0)
    have hzeros : (A.filter (fun m => !(m != 0))).length = 1 := by
      have hsub0 : ∀ m ∈ A.filter (fun m => !(m != 0)), m = 0 := by
        intro m hm
        have := (List.mem_filter.mp hm).2
        simp at this
        exact this
      have hmem0 : 0 ∈ A.filter (fun m => !(m != 0)) :=
        List.mem_filter.mpr ⟨h0, by simp⟩
      have hnd0 : (A.filter (fun m => !(m != 0))).Nodup := hnd.filter _
      match hL : A.filter (fun m => !(m != 0)) with
      | [] => rw [hL] at hmem0; simp at hmem0
      | [_] => simp
      | a :: b :: _ =>
        exfalso
        have ha : a = 0 := hsub0 a (by rw [hL]; simp)
        have hb : b = 0 := hsub0 b (by rw [hL]; simp)
        rw [hL] at hnd0
        have hab := (List.nodup_cons.mp hnd0).1
        apply hab
        rw [ha, hb]
        simp
    rw [hzeros] at hsplit
    exact hsplit
  have hheight : HeightAtMost F 5 := by
    intro c hc hchain
    cases c with
    | nil => simp
    | cons a t =>
      have haF : a ∈ F := hc a (by simp)
      have ha0 : a ≠ 0 := by
        have := (List.mem_filter.mp haF).2
        simp at this
        exact this
      have hcA : ∀ m ∈ (0 :: a :: t), m ∈ A := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact h0
        · exact (List.mem_filter.mp (hc m hm')).1
      have hchain0 : StrictChain (0 :: a :: t) :=
        StrictChain.cons (strictSubsetMask_zero ha0) hchain
      have hlen0 := hA (0 :: a :: t) hcA hchain0
      simp only [List.length_cons] at hlen0 ⊢
      omega
  have hfreq : ∀ x : Nat, freq F x = freq A x := by
    intro x
    unfold freq
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro m _
    by_cases hm : m = 0
    · subst hm
      simp [memBit]
    · simp [hm]
  exact ⟨hno, hlen, hheight, hfreq⟩

theorem cor_height6_with_bottom (A : Family) (hnd : A.Nodup)
    (h0 : 0 ∈ A) (hA : HeightAtMost A 6)
    (hstrict : HasStrictMajority (A.filter (fun m => m != 0))) :
    HasMajority A := by
  have hp := cor_height6_with_bottom_prep A hnd h0 hA
  obtain ⟨x, hx⟩ := hstrict
  refine ⟨x, ?_⟩
  have hlen : (A.filter (fun m => m != 0)).length + 1 = A.length := hp.2.1
  have hfr : freq (A.filter (fun m => m != 0)) x = freq A x := hp.2.2.2 x
  omega

theorem erase_ji_unionClosed (F : Family) (j : Nat) (hnd : F.Nodup)
    (hF : UnionClosed F) (hji : JoinIrreducible F j) :
    UnionClosed (F.erase j) := by
  intro a ha b hb
  have ha' := (mem_erase_iff_of_nodup hnd).mp ha
  have hb' := (mem_erase_iff_of_nodup hnd).mp hb
  have habF := hF a ha'.2 b hb'.2
  apply (mem_erase_iff_of_nodup hnd).mpr
  refine ⟨?_, habF⟩
  intro heq
  rcases hji.2 a ha'.2 b hb'.2 heq with h | h
  · exact ha'.1 h
  · exact hb'.1 h

theorem erase_ji_preserves (F : Family) (j : Nat) (hnd : F.Nodup)
    (hF : UnionClosed F) (hno : EmptySetFree F) (hh : HeightAtMost F 5)
    (hji : JoinIrreducible F j) :
    (F.erase j).Nodup ∧ UnionClosed (F.erase j) ∧ EmptySetFree (F.erase j) ∧
      HeightAtMost (F.erase j) 5 ∧ (F.erase j).length + 1 = F.length := by
  refine ⟨hnd.erase j, erase_ji_unionClosed F j hnd hF hji, ?_, ?_, length_erase_add_one hji.1⟩
  · intro h0
    exact hno ((mem_erase_iff_of_nodup hnd).mp h0).2
  · exact height_mono (fun _ hx => ((mem_erase_iff_of_nodup hnd).mp hx).2) hh

theorem filter_erase_length_eq (L : List Nat) (p : Nat → Bool) (j : Nat) (hj : j ∈ L) :
    ((L.erase j).filter p).length + (if p j then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => simp at hj
  | cons a t ih =>
    by_cases ha : a = j
    · subst ha
      simp [List.erase_cons_head, List.filter_cons]
      cases p a <;> simp <;> omega
    · have hjt : j ∈ t := by
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact False.elim (ha rfl)
        · exact hmem
      have hih := ih hjt
      have hne : (a == j) = false := beq_false_of_ne ha
      have herase : (a :: t).erase j = a :: t.erase j := by simp [hne]
      rw [herase]
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

theorem freq_erase_add (F : Family) (j x : Nat) (hj : j ∈ F) :
    freq (F.erase j) x + (if memBit x j then 1 else 0) = freq F x :=
  filter_erase_length_eq F (fun a => memBit x a) j hj

/-- Self-contained Lemma 2.2 (rho_c >= 3): in a minimal counterexample F of even
    cardinality 2*t where every non-critical element has frequency < t, no one or two
    join-irreducibles can cover all critical elements K. -/
theorem lemma_rho_c_ge_3_one (F : Family) (K t j : Nat)
    (hnd : F.Nodup) (hF : UnionClosed F) (hno : EmptySetFree F) (hh : HeightAtMost F 5)
    (hlen : F.length = 2 * t)
    (hji : JoinIrreducible F j)
    (hK : ∀ x, memBit x K = true → freq F x = t)
    (hnonK : ∀ x, memBit x K = false → freq F x < t)
    (hcov : subsetMask K j = true)
    (hred : HasStrictMajority (F.erase j)) : False := by
  have _hpr := erase_ji_preserves F j hnd hF hno hh hji
  obtain ⟨x, hx⟩ := hred
  have hfreq := freq_erase_add F j x hji.1
  have hlen' : (F.erase j).length + 1 = 2 * t := by
    have := length_erase_add_one hji.1
    omega
  by_cases hxK : memBit x K = true
  · have hfx := hK x hxK
    have hxj : memBit x j = true := memBit_of_subsetMask hcov hxK
    simp [hxj] at hfreq
    omega
  · simp only [Bool.not_eq_true] at hxK
    have hfx := hnonK x hxK
    cases hxj : memBit x j <;> simp [hxj] at hfreq <;> omega

theorem lemma_rho_c_ge_3_two (F : Family) (K t j1 j2 : Nat)
    (hnd : F.Nodup) (hF : UnionClosed F) (hno : EmptySetFree F) (hh : HeightAtMost F 5)
    (hlen : F.length = 2 * t) (hne : j1 ≠ j2)
    (hji1 : JoinIrreducible F j1) (hji2 : JoinIrreducible F j2)
    (hj2_not_j1 : ¬ ∃ a ∈ F.erase j1, ∃ b ∈ F.erase j1, (a ||| b) = j2)
    (hK : ∀ x, memBit x K = true → freq F x = t)
    (hnonK : ∀ x, memBit x K = false → freq F x < t)
    (hcov : ∀ x, memBit x K = true → memBit x j1 = true ∨ memBit x j2 = true)
    (hred : HasStrictMajority ((F.erase j1).erase j2)) : False := by
  have hpr1 := erase_ji_preserves F j1 hnd hF hno hh hji1
  have hj2_mem : j2 ∈ F.erase j1 := (mem_erase_iff_of_nodup hnd).mpr ⟨hne.symm, hji2.1⟩
  have hj2_ji : JoinIrreducible (F.erase j1) j2 := by
    refine ⟨hj2_mem, ?_⟩
    intro a ha b hb hab
    by_cases hres : a = j2 ∨ b = j2
    · exact hres
    · exfalso
      exact hj2_not_j1 ⟨a, ha, b, hb, hab⟩
  have _hpr2 := erase_ji_preserves (F.erase j1) j2 hpr1.1 hpr1.2.1 hpr1.2.2.1 hpr1.2.2.2.1 hj2_ji
  have hlen1 : (F.erase j1).length + 1 = 2 * t := by
    have := length_erase_add_one hji1.1
    omega
  have hlen2 : ((F.erase j1).erase j2).length + 1 = (F.erase j1).length :=
    length_erase_add_one hj2_mem
  obtain ⟨x, hx⟩ := hred
  have hfr1 := freq_erase_add F j1 x hji1.1
  have hfr2 := freq_erase_add (F.erase j1) j2 x hj2_mem
  by_cases hxK : memBit x K = true
  · have hfx := hK x hxK
    rcases hcov x hxK with hjx1 | hjx2
    · simp [hjx1] at hfr1
      cases hfrx2 : memBit x j2 <;> simp [hfrx2] at hfr2 <;> omega
    · simp [hjx2] at hfr2
      cases hfrx1 : memBit x j1 <;> simp [hfrx1] at hfr1 <;> omega
  · simp only [Bool.not_eq_true] at hxK
    have hfx := hnonK x hxK
    cases hfrx1 : memBit x j1 <;> cases hfrx2 : memBit x j2 <;> simp [hfrx1, hfrx2] at hfr1 hfr2 <;> omega

end FranklHeight5
