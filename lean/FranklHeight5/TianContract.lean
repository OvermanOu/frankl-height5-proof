import FranklHeight5.SetMask

/-!
# Unconditional Formalization of Tian (arXiv:2608.25147) T1–T4 and Lemmas 2.2–2.3

Proves from first principles on finite bitmask families (`Family := List Nat`, `0 sorry`,
zero external dependencies):
- Existence of a `(length, universe-size)`-minimal counterexample (`exists_minimal_counterexample`)
- Separation (`lem_separating`), singleton-freedom (`no_singletons`), parity and `|K| >= 3`
- Maximal avoiding sets `C_a` (`maxAvoid`), Hu staircase & `t >= 2n - 1` (`prop_t_ge_2n_sub_1`)
- Height-2 counting bound (`lem_h2_count`, `lem_h2_extremal_eq`)
- Tian's Height-4 Theorem (`thm_tian_height4`) and `n >= 5`, `t >= 9` at height 5
- Join-irreducible decomposition (`lem_ji_decomp`) & self-contained `rho_c >= 3` (`lem_rho_c_ge_3`)
- Critical coatoms `C_x = U \ {x}` (`thm_critical_coatom`)
- Critical-pair dichotomy & three-trace normal form (`thm_pair_dichotomy`, `thm_three_trace_normal`)
-/

namespace FranklHeight5

/-! ## Admissible Families and Minimal Counterexamples -/

def IsAdmissible (F : Family) : Prop :=
  F.Nodup ∧ F ≠ [] ∧ EmptySetFree F ∧ UnionClosed F

def IsCounterexample (h : Nat) (F : Family) : Prop :=
  IsAdmissible F ∧ HeightAtMost F h ∧ ¬ HasStrictMajority F

def MinimalCounterexample (h : Nat) (F : Family) : Prop :=
  IsCounterexample h F ∧
    (∀ G : Family, IsCounterexample h G → F.length ≤ G.length) ∧
    (∀ G : Family, IsCounterexample h G → G.length = F.length →
      maskCard (unionAll F) ≤ maskCard (unionAll G))

private theorem exists_min_by_univ (h len : Nat) (F0 : Family)
    (hF0 : IsCounterexample h F0) (hlen0 : F0.length = len)
    (hminL : ∀ G, IsCounterexample h G → len ≤ G.length) :
    ∃ F : Family, MinimalCounterexample h F := by
  have hex_u : ∀ k : Nat, (∃ G : Family, IsCounterexample h G ∧ G.length = len ∧ maskCard (unionAll G) = k) →
      ∃ F : Family, IsCounterexample h F ∧ F.length = len ∧
        ∀ G, IsCounterexample h G → G.length = len → maskCard (unionAll F) ≤ maskCard (unionAll G) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨G, hG, hGL, hGk⟩
      by_cases hbest : ∀ G', IsCounterexample h G' → G'.length = len → k ≤ maskCard (unionAll G')
      · refine ⟨G, hG, hGL, ?_⟩
        intro G' hG' hG'L
        rw [hGk]
        exact hbest G' hG' hG'L
      · have hsm : ∃ k' < k, ∃ G', IsCounterexample h G' ∧ G'.length = len ∧ maskCard (unionAll G') = k' :=
          Classical.byContradiction fun hnone => by
            apply hbest
            intro G' hG' hG'L
            exact Nat.le_of_not_lt fun hlt => hnone ⟨maskCard (unionAll G'), hlt, G', hG', hG'L, rfl⟩
        rcases hsm with ⟨k', hk', G', hG', hG'L, hG'k⟩
        exact ih k' hk' ⟨G', hG', hG'L, hG'k⟩
  obtain ⟨F, hF, hFL, hFminU⟩ := hex_u (maskCard (unionAll F0)) ⟨F0, hF0, hlen0, rfl⟩
  refine ⟨F, hF, ?_, ?_⟩
  · intro G hG
    rw [hFL]
    exact hminL G hG
  · intro G hG hGL
    rw [hFL] at hGL
    exact hFminU G hG hGL

theorem exists_minimal_counterexample (h : Nat) (F0 : Family) (hF0 : IsCounterexample h F0) :
    ∃ F : Family, MinimalCounterexample h F := by
  have hex_l : ∀ len : Nat, (∃ G : Family, IsCounterexample h G ∧ G.length = len) →
      ∃ F : Family, MinimalCounterexample h F := by
    intro len
    induction len using Nat.strongRecOn with
    | ind len ih =>
      rintro ⟨G, hG, hGL⟩
      by_cases hbest : ∀ G', IsCounterexample h G' → len ≤ G'.length
      · exact exists_min_by_univ h len G hG hGL hbest
      · have hsm : ∃ len' < len, ∃ G', IsCounterexample h G' ∧ G'.length = len' :=
          Classical.byContradiction fun hnone => by
            apply hbest
            intro G' hG'
            exact Nat.le_of_not_lt fun hlt => hnone ⟨G'.length, hlt, G', hG', rfl⟩
        rcases hsm with ⟨len', hlt, G', hG', hG'L⟩
        exact ih len' hlt ⟨G', hG', hG'L⟩
  exact hex_l F0.length ⟨F0, hF0, rfl⟩

/-! ## Singleton-Freedom, Minimal Members, and Height Bounds -/

theorem freq_add_not_freq (F : Family) (x : Nat) :
    freq F x + (F.filter (fun a => !memBit x a)).length = F.length := by
  unfold freq
  exact length_filter_add_not F (fun a => memBit x a)

theorem maskCard_eq_one_iff {a : Nat} :
    maskCard a = 1 ↔ ∃ p : Nat, a = 1 <<< p := by
  constructor
  · intro hc
    cases hL : maskElems a with
    | nil => unfold maskCard at hc; rw [hL] at hc; simp at hc
    | cons p rest =>
      have hlen : (p :: rest).length = 1 := by unfold maskCard at hc; rwa [hL] at hc
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hrest
      refine ⟨p, ?_⟩
      apply mask_ext.mp
      intro y
      rw [memBit_one_shiftLeft]
      by_cases hyp : y = p
      · subst hyp
        have hp : y ∈ maskElems a := by rw [hL]; simp
        simp [mem_maskElems.mp hp]
      · have hy_not : y ∉ maskElems a := by rw [hL]; simp [hyp]
        have hyf : memBit y a = false := Bool.eq_false_iff.mpr fun ht => hy_not (mem_maskElems.mpr ht)
        simp [hyf, hyp]
  · rintro ⟨p, rfl⟩
    exact maskCard_one_shiftLeft p

theorem no_singletons {h : Nat} {F : Family} (hF : IsCounterexample h F) :
    ∀ a ∈ F, 2 ≤ maskCard a := by
  rcases hF with ⟨⟨hnd, _, hno, huc⟩, _, hmaj⟩
  intro a ha
  have hne0 : a ≠ 0 := fun h0 => hno (h0 ▸ ha)
  have hpos : 1 ≤ maskCard a := maskCard_pos_iff.mpr hne0
  exact Classical.byContradiction fun hlt => by
    have hc1 : maskCard a = 1 := by omega
    obtain ⟨p, rfl⟩ := maskCard_eq_one_iff.mp hc1
    let A0 := F.filter (fun m => !memBit p m)
    let A1 := (F.filter (fun m => memBit p m)).filter (fun m => m != (1 <<< p))
    have hinj : A0.length ≤ A1.length := by
      apply card_le_of_injOn (fun m => m ||| (1 <<< p)) (hnd.filter _)
      · intro m hm
        have hm' := List.mem_filter.mp hm
        have hmem_or : (m ||| (1 <<< p)) ∈ F := huc m hm'.1 (1 <<< p) ha
        have hbit : memBit p (m ||| (1 <<< p)) = true := by
          rw [memBit_or, memBit_one_shiftLeft]; simp
        have hne1 : (m ||| (1 <<< p)) ≠ (1 <<< p) := by
          intro heq
          have hm0 : m = 0 := by
            apply mask_ext.mp
            intro x
            rw [memBit_zero]
            by_cases hxp : x = p
            · subst hxp; simpa using hm'.2
            · have hbit_x := congrArg (memBit x) heq
              rw [memBit_or, memBit_one_shiftLeft] at hbit_x
              rw [show (x == p) = false from beq_false_of_ne hxp] at hbit_x
              simpa using hbit_x
          exact hno (hm0 ▸ hm'.1)
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hmem_or, hbit⟩, by simp [hne1]⟩
      · intro m1 hm1 m2 hm2 heq
        have hm1f : memBit p m1 = false := by simpa using (List.mem_filter.mp hm1).2
        have hm2f : memBit p m2 = false := by simpa using (List.mem_filter.mp hm2).2
        apply mask_ext.mp
        intro x
        by_cases hxp : x = p
        · subst hxp; rw [hm1f, hm2f]
        · have hx := congrArg (memBit x) heq
          rw [memBit_or, memBit_or, memBit_one_shiftLeft] at hx
          rw [show (x == p) = false from beq_false_of_ne hxp] at hx
          simpa using hx
    have hsplit : F.length = A0.length + (F.filter (fun m => memBit p m)).length := by
      have := freq_add_not_freq F p
      unfold freq at this
      dsimp only [A0]
      omega
    have hltA1 : A1.length + 1 ≤ (F.filter (fun m => memBit p m)).length := by
      dsimp only [A1]
      exact nodup_strict_filter_length_lt (F.filter (fun m => memBit p m)) (fun m => m != (1 <<< p))
        (List.mem_filter.mpr ⟨ha, by rw [memBit_one_shiftLeft]; simp⟩) (by simp)
    apply hmaj
    refine ⟨p, ?_⟩
    unfold freq
    omega

theorem exists_minimal_member (G : Family) (hne : G ≠ []) :
    ∃ A ∈ G, ∀ B ∈ G, strictSubsetMask B A = false := by
  induction G with
  | nil => exact False.elim (hne rfl)
  | cons x t ih =>
    cases t with
    | nil =>
      refine ⟨x, by simp, fun B hB => ?_⟩
      simp only [List.mem_singleton] at hB
      subst hB
      simp [strictSubsetMask]
    | cons y s =>
      obtain ⟨M, hMt, hMmin⟩ := ih (by simp)
      by_cases hlt : strictSubsetMask x M = true
      · refine ⟨x, by simp, fun B hB => ?_⟩
        rcases List.mem_cons.mp hB with rfl | hBt
        · simp [strictSubsetMask]
        · exact Classical.byContradiction fun hnot => by
            cases hbx : strictSubsetMask B x with
            | false => exact hnot (by simp [hbx])
            | true =>
              have hBM : strictSubsetMask B M = true := strictSubsetMask_trans hbx hlt
              have hf := hMmin B hBt
              rw [hBM] at hf
              cases hf
      · refine ⟨M, List.mem_cons_of_mem x hMt, fun B hB => ?_⟩
        rcases List.mem_cons.mp hB with rfl | hBt
        · exact Bool.eq_false_iff.mpr hlt
        · exact hMmin B hBt

theorem strictChain_card_bound {c : List Nat} {U : Nat}
    (hsub : ∀ a ∈ c, subsetMask a U = true) (hch : StrictChain c) :
    match c with
    | [] => True
    | bot :: _ => maskCard bot + c.length ≤ maskCard U + 1 := by
  induction hch with
  | nil => trivial
  | singleton a =>
    have := maskCard_le_of_subset (hsub a (by simp))
    simp; omega
  | @cons a b t hab _ ih =>
    have hrec := ih (fun x hx => hsub x (by simp [hx]))
    have hlt := maskCard_lt_of_strictSubset hab
    simp only [List.length_cons] at hrec ⊢
    omega

theorem height_le_of_min_card_ge2 {F : Family} {U : Nat}
    (hge2 : ∀ a ∈ F, 2 ≤ maskCard a)
    (hsub : ∀ a ∈ F, subsetMask a U = true)
    (hU : maskCard U ≤ 4) : HeightAtMost F 3 := by
  intro c hc hchain
  have hb := strictChain_card_bound (fun a ha => hsub a (hc a ha)) hchain
  cases c with
  | nil => simp
  | cons bot rest =>
    have h2 := hge2 bot (hc bot (by simp))
    omega

/-! ## Separating Reduction (`lem_separating`) -/

theorem sdiffMask_one_bit_or {a b y : Nat} :
    sdiffMask (a ||| b) (1 <<< y) = (sdiffMask a (1 <<< y) ||| sdiffMask b (1 <<< y)) := by
  apply mask_ext.mp
  intro x
  simp only [memBit_or, memBit_sdiffMask]
  cases memBit x a <;> cases memBit x b <;> cases memBit x (1 <<< y) <;> rfl

theorem sdiffMask_one_bit_inj {x y a b : Nat} (hne : x ≠ y)
    (hxa : memBit x a = memBit y a) (hxb : memBit x b = memBit y b)
    (heq : sdiffMask a (1 <<< y) = sdiffMask b (1 <<< y)) : a = b := by
  have hxab : memBit x a = memBit x b := by
    have h1 := congrArg (memBit x) heq
    rw [memBit_sdiffMask, memBit_sdiffMask, memBit_one_shiftLeft] at h1
    rw [show (x == y) = false from beq_false_of_ne hne] at h1
    simpa using h1
  apply mask_ext.mp
  intro z
  by_cases hzy : z = y
  · subst hzy
    rw [← hxa, ← hxb, hxab]
  · have h1 := congrArg (memBit z) heq
    rw [memBit_sdiffMask, memBit_sdiffMask, memBit_one_shiftLeft] at h1
    rw [show (z == y) = false from beq_false_of_ne hzy] at h1
    simpa using h1

theorem lem_separating {h : Nat} {F : Family} (hF : MinimalCounterexample h F)
    {x y : Nat} (_hx : memBit x (unionAll F) = true) (hy : memBit y (unionAll F) = true)
    (hne : x ≠ y) :
    ∃ a ∈ F, memBit x a ≠ memBit y a := by
  exact Classical.byContradiction fun hnone => by
    have hall : ∀ a ∈ F, memBit x a = memBit y a := by
      intro a ha
      exact Classical.byContradiction fun hne' => hnone ⟨a, ha, hne'⟩
    let F' := F.map (fun a => sdiffMask a (1 <<< y))
    have hnd' : F'.Nodup :=
      nodup_map_of_injOn hF.1.1.1 fun a ha b hb heq =>
        sdiffMask_one_bit_inj hne (hall a ha) (hall b hb) heq
    have hne' : F' ≠ [] := by
      intro hem
      rw [List.map_eq_nil_iff] at hem
      exact hF.1.1.2.1 hem
    have hno' : EmptySetFree F' := by
      intro h0
      rw [List.mem_map] at h0
      rcases h0 with ⟨a, ha, ha0⟩
      have hcard := no_singletons hF.1 a ha
      have hs := maskCard_sdiff_general a (1 <<< y)
      have hc1 : maskCard (a &&& (1 <<< y)) ≤ 1 := by
        have := maskCard_le_of_subset (subsetMask_and_right a (1 <<< y))
        rw [maskCard_one_shiftLeft] at this
        exact this
      rw [ha0, maskCard_zero] at hs
      omega
    have huc' : UnionClosed F' := by
      intro a ha b hb
      rw [List.mem_map] at ha hb ⊢
      rcases ha with ⟨a0, ha0, rfl⟩
      rcases hb with ⟨b0, hb0, rfl⟩
      exact ⟨a0 ||| b0, hF.1.1.2.2.2 a0 ha0 b0 hb0, sdiffMask_one_bit_or⟩
    have hH' : HeightAtMost F' h := by
      intro c hc hch
      have hex : ∀ c : List Nat, (∀ z ∈ c, z ∈ F') → StrictChain c →
          ∃ c0 : List Nat, c0.map (fun a => sdiffMask a (1 <<< y)) = c ∧ (∀ a ∈ c0, a ∈ F) ∧ StrictChain c0 := by
        intro c hc hch
        induction hch with
        | nil => exact ⟨[], rfl, (fun _ h => nomatch h), StrictChain.nil⟩
        | singleton a =>
          have ha := hc a (by simp)
          rw [List.mem_map] at ha
          rcases ha with ⟨a0, ha0, rfl⟩
          exact ⟨[a0], rfl, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact ha0,
            StrictChain.singleton a0⟩
        | @cons a b t hab _ ih =>
          obtain ⟨c0, hmap, hc0, hch0⟩ := ih (fun z hz => hc z (by simp [hz]))
          have ha := hc a (by simp)
          rw [List.mem_map] at ha
          rcases ha with ⟨a0, ha0, rfl⟩
          cases c0 with
          | nil => simp at hmap
          | cons b0 c0t =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            have hb0 := hc0 b0 (by simp)
            have hst_sd : strictSubsetMask (sdiffMask a0 (1 <<< y)) (sdiffMask b0 (1 <<< y)) = true := by
              rwa [hmap.1]
            have hsub_a0b0 : subsetMask a0 b0 = true := by
              rw [subsetMask_iff]
              intro z hza0
              by_cases hzy : z = y
              · subst z
                rw [← hall a0 ha0] at hza0
                have hzb0' : memBit x (sdiffMask b0 (1 <<< y)) = true := by
                  have hxa0' : memBit x (sdiffMask a0 (1 <<< y)) = true := by
                    rw [memBit_sdiffMask, memBit_one_shiftLeft, show (x == y) = false from beq_false_of_ne hne]
                    simp [hza0]
                  exact subsetMask_iff.mp (strictSubsetMask_iff.mp hst_sd).2 x hxa0'
                rw [memBit_sdiffMask] at hzb0'
                have hx_b0 := ((Bool.and_eq_true _ _).mp hzb0').1
                rwa [hall b0 hb0] at hx_b0
              · have hza0' : memBit z (sdiffMask a0 (1 <<< y)) = true := by
                  rw [memBit_sdiffMask, memBit_one_shiftLeft, show (z == y) = false from beq_false_of_ne hzy]
                  simp [hza0]
                have hzb0' := subsetMask_iff.mp (strictSubsetMask_iff.mp hst_sd).2 z hza0'
                rw [memBit_sdiffMask] at hzb0'
                exact ((Bool.and_eq_true _ _).mp hzb0').1
            have hne_a0b0 : a0 ≠ b0 := fun heq =>
              (strictSubsetMask_iff.mp hst_sd).1 (by rw [heq])
            have hst0 : strictSubsetMask a0 b0 = true := strictSubsetMask_iff.mpr ⟨hne_a0b0, hsub_a0b0⟩
            refine ⟨a0 :: b0 :: c0t, ?_, ?_, StrictChain.cons hst0 hch0⟩
            · simp [hmap.1, hmap.2]
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hzt
              · exact ha0
              · exact hc0 z hzt
      obtain ⟨c0, hmap, hc0, hch0⟩ := hex c hc hch
      have hlen : c0.length = c.length := by rw [← hmap, List.length_map]
      rw [← hlen]
      exact hF.1.2.1 c0 hc0 hch0
    have hfreq' : ∀ z, z ≠ y → freq F' z = freq F z := by
      intro z hzy
      unfold freq F'
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro a _
      simp only [Function.comp, memBit_sdiffMask, memBit_one_shiftLeft]
      rw [show (z == y) = false from beq_false_of_ne hzy]
      simp
    have hfreq_y' : freq F' y = 0 := by
      unfold freq F'
      rw [List.filter_map, List.length_map]
      have hf : F.filter (memBit y ∘ fun a => sdiffMask a (1 <<< y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a _
        simp [Function.comp, memBit_sdiffMask, memBit_one_shiftLeft]
      rw [hf, List.length_nil]
    have hmaj' : ¬ HasStrictMajority F' := by
      rintro ⟨z, hz⟩
      by_cases hzy : z = y
      · subst hzy; rw [hfreq_y'] at hz; omega
      · rw [hfreq' z hzy] at hz
        have : F'.length = F.length := by simp [F']
        rw [this] at hz
        exact hF.1.2.2 ⟨z, hz⟩
    have hce' : IsCounterexample h F' := ⟨⟨hnd', hne', hno', huc'⟩, hH', hmaj'⟩
    have hlen' : F'.length = F.length := by simp [F']
    have hminU := hF.2.2 F' hce' hlen'
    have hsubU : subsetMask (unionAll F') (sdiffMask (unionAll F) (1 <<< y)) = true := by
      rw [unionAll_subset_iff]
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      rw [subsetMask_iff]
      intro z hz
      rw [memBit_sdiffMask] at hz ⊢
      have := (Bool.and_eq_true _ _).mp hz
      exact (Bool.and_eq_true _ _).mpr ⟨subsetMask_iff.mp (subset_unionAll ha) z this.1, this.2⟩
    have hstU : strictSubsetMask (unionAll F') (unionAll F) = true := by
      rw [strictSubsetMask_iff]
      refine ⟨?_, subsetMask_trans hsubU (subsetMask_sdiff_left _ _)⟩
      intro heq
      have h1 : memBit y (unionAll F') = true := heq ▸ hy
      have h2 := subsetMask_iff.mp hsubU y h1
      rw [memBit_sdiffMask, memBit_one_shiftLeft] at h2
      simp at h2
    have hltU := maskCard_lt_of_strictSubset hstU
    omega

/-! ## Parity, Critical Elements (`|K| >= 3`), and Maximal Avoiding Sets `C_a` -/

def critMask (F : Family) (t : Nat) : Nat :=
  (maskElems (unionAll F)).foldl
    (fun acc x => if freq F x == t then acc ||| (1 <<< x) else acc) 0

private theorem memBit_critMask_foldl (L : List Nat) (F : Family) (t acc y : Nat) :
    memBit y (L.foldl (fun acc x => if freq F x == t then acc ||| (1 <<< x) else acc) acc) =
      (memBit y acc || L.any (fun x => decide (y = x) && (freq F x == t))) := by
  induction L generalizing acc with
  | nil => simp
  | cons x tL ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hfx : (freq F x == t) = true
    · simp only [hfx, ↓reduceIte, memBit_or, memBit_one_shiftLeft, Bool.and_true]
      cases memBit y acc <;> by_cases hyx : y = x <;> simp [hyx]
    · have hff : (freq F x == t) = false := Bool.eq_false_iff.mpr hfx
      rw [hff]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]

theorem memBit_critMask (F : Family) (t x : Nat) :
    memBit x (critMask F t) = (memBit x (unionAll F) && (freq F x == t)) := by
  unfold critMask
  rw [memBit_critMask_foldl, memBit_zero, Bool.false_or]
  cases hU : memBit x (unionAll F) with
  | false =>
    simp only [Bool.false_and, List.any_eq_false]
    intro y hy
    by_cases hxy : x = y
    · subst hxy
      exact absurd (mem_maskElems.mp hy) (by rw [hU]; decide)
    · simp [hxy]
  | true =>
    cases hfx : (freq F x == t) with
    | false =>
      simp only [Bool.true_and, List.any_eq_false]
      intro y _
      by_cases hxy : x = y
      · subst hxy; simp only [decide_true, hfx, Bool.and_false]; exact Bool.false_ne_true
      · simp only [decide_eq_false hxy, Bool.false_and]; exact Bool.false_ne_true
    | true =>
      simp only [Bool.true_and, List.any_eq_true]
      exact ⟨x, mem_maskElems.mpr hU, by simp only [decide_true, hfx, Bool.and_true]⟩

theorem memBit_critMask_iff (F : Family) (t x : Nat) :
    memBit x (critMask F t) = true ↔ memBit x (unionAll F) = true ∧ freq F x = t := by
  rw [memBit_critMask, Bool.and_eq_true, beq_iff_eq]

private theorem erase_minimal_preserves {h : Nat} {F : Family} (hF : MinimalCounterexample h F)
    {A0 : Nat} (_hA0 : A0 ∈ F) (hmin : ∀ B ∈ F, strictSubsetMask B A0 = false) :
    (F.erase A0).Nodup ∧ EmptySetFree (F.erase A0) ∧ UnionClosed (F.erase A0) ∧ HeightAtMost (F.erase A0) h := by
  have hnd := hF.1.1.1
  refine ⟨hnd.erase A0, ?_, ?_, height_mono (fun _ hx => (mem_erase_iff_of_nodup hnd).mp hx |>.2) hF.1.2.1⟩
  · intro h0
    exact hF.1.1.2.2.1 ((mem_erase_iff_of_nodup hnd).mp h0).2
  · intro a ha b hb
    have ha' := (mem_erase_iff_of_nodup hnd).mp ha
    have hb' := (mem_erase_iff_of_nodup hnd).mp hb
    have hab := hF.1.1.2.2.2 a ha'.2 b hb'.2
    apply (mem_erase_iff_of_nodup hnd).mpr
    refine ⟨?_, hab⟩
    intro heq
    have hsub : subsetMask a A0 = true := by rw [← heq]; exact subsetMask_or_left a b
    have hf := hmin a ha'.2
    exact ha'.1 (Classical.byContradiction fun hne => by
      have hst : strictSubsetMask a A0 = true := strictSubsetMask_iff.mpr ⟨hne, hsub⟩
      rw [hst] at hf; cases hf)

theorem lem_even_and_critical_three {h : Nat} {F : Family} (hF : MinimalCounterexample h F) :
    ∃ t : Nat, t ≥ 2 ∧ F.length = 2 * t ∧ (∀ x : Nat, freq F x ≤ t) ∧ maskCard (critMask F t) ≥ 3 := by
  have hnd := hF.1.1.1
  have hne := hF.1.1.2.1
  have hno := hF.1.1.2.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  have hmaj := hF.1.2.2
  have hle_half : ∀ t0 : Nat, F.length = 2 * t0 ∨ F.length = 2 * t0 + 1 → ∀ x, freq F x ≤ t0 := by
    intro t0 _ x
    exact Classical.byContradiction fun hgt => by
      apply hmaj
      refine ⟨x, ?_⟩
      omega
  have heven : ∃ t : Nat, F.length = 2 * t := by
    by_cases hmod : F.length % 2 = 0
    · exact ⟨F.length / 2, by omega⟩
    · exfalso
      let t0 := F.length / 2
      have hlen_odd : F.length = 2 * t0 + 1 := by omega
      obtain ⟨A0, hA0, hmin0⟩ := exists_minimal_member F hne
      have hpr := erase_minimal_preserves hF hA0 hmin0
      have hlen1 : (F.erase A0).length = 2 * t0 := by
        have := length_erase_add_one hA0
        omega
      have ht0_pos : t0 ≥ 1 := by
        by_cases ht0 : t0 ≥ 1
        · exact ht0
        · exfalso
          have ht0_eq : t0 = 0 := by omega
          rw [ht0_eq] at hlen_odd
          have : F = [A0] := by
            cases F with
            | nil => simp at hne
            | cons u v =>
              cases v with
              | nil => simp at hA0; subst hA0; rfl
              | cons _ _ => simp at hlen_odd
          have hA0_ne0 : A0 ≠ 0 := fun h0 => hno (h0 ▸ hA0)
          have hpos := maskCard_pos_iff.mpr hA0_ne0
          cases hms : maskElems A0 with
          | nil => unfold maskCard at hpos; rw [hms] at hpos; simp at hpos
          | cons x _ =>
            have hxA0 := mem_maskElems.mp (by rw [hms]; simp : x ∈ maskElems A0)
            apply hmaj
            refine ⟨x, ?_⟩
            unfold freq
            rw [this]
            simp [hxA0]
      have hne1 : F.erase A0 ≠ [] := by
        intro hem; rw [hem, List.length_nil] at hlen1; omega
      have hmaj1 : ¬ HasStrictMajority (F.erase A0) := by
        rintro ⟨x, hx⟩
        have hfx := hle_half t0 (Or.inr hlen_odd) x
        have hfr : freq (F.erase A0) x + (if memBit x A0 then 1 else 0) = freq F x := freq_erase_add F A0 x hA0
        omega
      have hce1 : IsCounterexample h (F.erase A0) := ⟨⟨hpr.1, hne1, hpr.2.1, hpr.2.2.1⟩, hpr.2.2.2, hmaj1⟩
      have hminL := hF.2.1 (F.erase A0) hce1
      omega
  obtain ⟨t, ht_eq⟩ := heven
  have hfx_le : ∀ x, freq F x ≤ t := hle_half t (Or.inl ht_eq)
  have ht2 : t ≥ 2 := by
    by_cases ht1 : t ≥ 2
    · exact ht1
    · exfalso
      have ht_pos : t ≥ 1 := by
        cases t with
        | zero => cases hFnil : F with | nil => exact absurd hFnil hne | cons _ _ => simp [hFnil] at ht_eq
        | succ _ => omega
      have ht_eq1 : t = 1 := by omega
      rw [ht_eq1] at ht_eq
      obtain ⟨A0, hA0, hmin0⟩ := exists_minimal_member F hne
      have hA0_ne0 : A0 ≠ 0 := fun h0 => hno (h0 ▸ hA0)
      have hpos := maskCard_pos_iff.mpr hA0_ne0
      cases hms : maskElems A0 with
      | nil => unfold maskCard at hpos; rw [hms] at hpos; simp at hpos
      | cons x _ =>
        have hxA0 := mem_maskElems.mp (by rw [hms]; simp : x ∈ maskElems A0)
        have hlen1 : (F.erase A0).length = 1 := by
          have := length_erase_add_one hA0
          omega
        cases hF1 : F.erase A0 with
        | nil => rw [hF1] at hlen1; simp at hlen1
        | cons A1 rest =>
          have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => rw [hF1] at hlen1; simp at hlen1
          subst hrest
          have hA1 : A1 ∈ F.erase A0 := by rw [hF1]; simp
          have hA1' := (mem_erase_iff_of_nodup hnd).mp hA1
          have hor : (A0 ||| A1) ∈ F := huc A0 hA0 A1 hA1'.2
          have hor_mem : (A0 ||| A1) = A0 ∨ (A0 ||| A1) = A1 := by
            have hmem1 : (A0 ||| A1) = A0 ∨ (A0 ||| A1) ∈ F.erase A0 := by
              by_cases heq0 : (A0 ||| A1) = A0
              · exact Or.inl heq0
              · exact Or.inr ((mem_erase_iff_of_nodup hnd).mpr ⟨heq0, hor⟩)
            rcases hmem1 with h0 | h1
            · exact Or.inl h0
            · rw [hF1, List.mem_singleton] at h1; exact Or.inr h1
          have hsub01 : subsetMask A0 A1 = true := by
            rcases hor_mem with heq0 | heq1
            · exfalso
              have hsub : subsetMask A1 A0 = true := by rw [← heq0]; exact subsetMask_or_right A0 A1
              have hf := hmin0 A1 hA1'.2
              have hst : strictSubsetMask A1 A0 = true := strictSubsetMask_iff.mpr ⟨hA1'.1, hsub⟩
              rw [hst] at hf
              cases hf
            · rw [← heq1]; exact subsetMask_or_left A0 A1
          have hxA1 : memBit x A1 = true := subsetMask_iff.mp hsub01 x hxA0
          have hfr1 : freq (F.erase A0) x = 1 := by
            unfold freq; rw [hF1]; simp [hxA1]
          have hfrF : freq F x = 2 := by
            have := freq_erase_add F A0 x hA0
            rw [hfr1, hxA0] at this
            have h1 : 2 = freq F x := by simpa using this
            exact h1.symm
          apply hmaj
          refine ⟨x, ?_⟩
          omega
  -- Now extract x, y, z with freq = t
  obtain ⟨A0, hA0, hmin0⟩ := exists_minimal_member F hne
  have hpr1 := erase_minimal_preserves hF hA0 hmin0
  have hlen1 : (F.erase A0).length = 2 * t - 1 := by
    have := length_erase_add_one hA0
    omega
  have hne1 : F.erase A0 ≠ [] := by
    intro hem; rw [hem, List.length_nil] at hlen1; omega
  have hmaj1 : HasStrictMajority (F.erase A0) := Classical.byContradiction fun hnot => by
    have hce1 : IsCounterexample h (F.erase A0) := ⟨⟨hpr1.1, hne1, hpr1.2.1, hpr1.2.2.1⟩, hpr1.2.2.2, hnot⟩
    have hminL := hF.2.1 (F.erase A0) hce1
    omega
  obtain ⟨x, hx1⟩ := hmaj1
  have hfrx1 := freq_erase_add F A0 x hA0
  have hfx_t : freq F x = t := by
    have := hfx_le x
    omega
  have hx_not_A0 : memBit x A0 = false := by
    cases hb : memBit x A0 with
    | false => rfl
    | true => rw [hb] at hfrx1; simp only [↓reduceIte] at hfrx1; omega
  -- Pick minimal Ax in F_x
  have hFx_ne : F.filter (fun a => memBit x a) ≠ [] := by
    intro hem
    have h0 : freq F x = 0 := by unfold freq; rw [hem, List.length_nil]
    omega
  obtain ⟨Ax, hAx_f, hAx_min⟩ := exists_minimal_member (F.filter (fun a => memBit x a)) hFx_ne
  have hAx_pair := List.mem_filter.mp hAx_f
  have hAx : Ax ∈ F := hAx_pair.1
  have hxAx : memBit x Ax = true := hAx_pair.2
  have hne_0x : A0 ≠ Ax := fun heq => by rw [← heq, hx_not_A0] at hxAx; cases hxAx
  have hAx_no_sub : ∀ B ∈ F, strictSubsetMask B Ax = true → memBit x B = true → False := by
    intro B hBF hst hxB
    have hBf := List.mem_filter.mpr ⟨hBF, hxB⟩
    have hf := hAx_min B hBf
    rw [hst] at hf
    cases hf
  have hpr2 : (F.erase A0 |>.erase Ax).Nodup ∧ EmptySetFree (F.erase A0 |>.erase Ax) ∧
      UnionClosed (F.erase A0 |>.erase Ax) ∧ HeightAtMost (F.erase A0 |>.erase Ax) h := by
    refine ⟨hpr1.1.erase Ax, ?_, ?_, height_mono (fun _ z => ((mem_erase_iff_of_nodup hpr1.1).mp z).2) hpr1.2.2.2⟩
    · intro h0; exact hpr1.2.1 ((mem_erase_iff_of_nodup hpr1.1).mp h0).2
    · intro a ha b hb
      have ha' := (mem_erase_iff_of_nodup hpr1.1).mp ha
      have hb' := (mem_erase_iff_of_nodup hpr1.1).mp hb
      have hab1 := hpr1.2.2.1 a ha'.2 b hb'.2
      apply (mem_erase_iff_of_nodup hpr1.1).mpr
      refine ⟨?_, hab1⟩
      intro heq
      have hsub_a : subsetMask a Ax = true := by rw [← heq]; exact subsetMask_or_left a b
      have hsub_b : subsetMask b Ax = true := by rw [← heq]; exact subsetMask_or_right a b
      have haF := ((mem_erase_iff_of_nodup hnd).mp ha'.2).2
      have hbF := ((mem_erase_iff_of_nodup hnd).mp hb'.2).2
      have hx_or : memBit x a = true ∨ memBit x b = true := by
        have := congrArg (memBit x) heq
        rw [memBit_or, hxAx] at this
        cases ha_x : memBit x a <;> cases hb_x : memBit x b <;> simp [ha_x, hb_x] at this ⊢
      rcases hx_or with hxa | hxb
      · exact hAx_no_sub a haF (strictSubsetMask_iff.mpr ⟨ha'.1, hsub_a⟩) hxa
      · exact hAx_no_sub b hbF (strictSubsetMask_iff.mpr ⟨hb'.1, hsub_b⟩) hxb
  have hAx1 : Ax ∈ F.erase A0 := (mem_erase_iff_of_nodup hnd).mpr ⟨hne_0x.symm, hAx⟩
  have hlen2 : (F.erase A0 |>.erase Ax).length = 2 * t - 2 := by
    have := length_erase_add_one hAx1
    omega
  have hne2 : (F.erase A0 |>.erase Ax) ≠ [] := by
    intro hem; rw [hem, List.length_nil] at hlen2; omega
  have hmaj2 : HasStrictMajority (F.erase A0 |>.erase Ax) := Classical.byContradiction fun hnot => by
    have hce2 : IsCounterexample h (F.erase A0 |>.erase Ax) :=
      ⟨⟨hpr2.1, hne2, hpr2.2.1, hpr2.2.2.1⟩, hpr2.2.2.2, hnot⟩
    have hminL := hF.2.1 _ hce2
    omega
  obtain ⟨y, hy2⟩ := hmaj2
  have hfry1 := freq_erase_add F A0 y hA0
  have hfry2 := freq_erase_add (F.erase A0) Ax y hAx1
  have hfy_t : freq F y = t := by
    have := hfx_le y
    omega
  have hy_not_Ax : memBit y Ax = false := by
    cases hb : memBit y Ax with
    | false => rfl
    | true => rw [hb] at hfry2; simp only [↓reduceIte] at hfry2; omega
  have hxy : x ≠ y := fun heq => by rw [← heq, hxAx] at hy_not_Ax; cases hy_not_Ax
  -- Pick minimal Ay in F_y, deduce third critical element z
  have hFy_ne : F.filter (fun a => memBit y a) ≠ [] := by
    intro hem
    have h0 : freq F y = 0 := by unfold freq; rw [hem, List.length_nil]
    omega
  obtain ⟨Ay, hAy_f, hAy_min⟩ := exists_minimal_member (F.filter (fun a => memBit y a)) hFy_ne
  have hAy_pair := List.mem_filter.mp hAy_f
  have hAy : Ay ∈ F := hAy_pair.1
  have hyAy : memBit y Ay = true := hAy_pair.2
  have hne_xy : Ax ≠ Ay := fun heq => by rw [← heq, hy_not_Ax] at hyAy; cases hyAy
  have hAy_no_sub : ∀ B ∈ F, strictSubsetMask B Ay = true → memBit y B = true → False := by
    intro B hBF hst hyB
    have hf := hAy_min B (List.mem_filter.mpr ⟨hBF, hyB⟩)
    rw [hst] at hf
    cases hf
  have hpr_x : (F.erase Ax).Nodup ∧ EmptySetFree (F.erase Ax) ∧ UnionClosed (F.erase Ax) ∧ HeightAtMost (F.erase Ax) h := by
    refine ⟨hnd.erase Ax, ?_, ?_, height_mono (fun _ z => ((mem_erase_iff_of_nodup hnd).mp z).2) hH⟩
    · intro h0; exact hno ((mem_erase_iff_of_nodup hnd).mp h0).2
    · intro a ha b hb
      have ha' := (mem_erase_iff_of_nodup hnd).mp ha
      have hb' := (mem_erase_iff_of_nodup hnd).mp hb
      have hab := huc a ha'.2 b hb'.2
      apply (mem_erase_iff_of_nodup hnd).mpr
      refine ⟨?_, hab⟩
      intro heq
      have hsub_a : subsetMask a Ax = true := by rw [← heq]; exact subsetMask_or_left a b
      have hsub_b : subsetMask b Ax = true := by rw [← heq]; exact subsetMask_or_right a b
      have hx_or : memBit x a = true ∨ memBit x b = true := by
        have := congrArg (memBit x) heq
        rw [memBit_or, hxAx] at this
        cases ha_x : memBit x a <;> cases hb_x : memBit x b <;> simp [ha_x, hb_x] at this ⊢
      rcases hx_or with hxa | hxb
      · exact hAx_no_sub a ha'.2 (strictSubsetMask_iff.mpr ⟨ha'.1, hsub_a⟩) hxa
      · exact hAx_no_sub b hb'.2 (strictSubsetMask_iff.mpr ⟨hb'.1, hsub_b⟩) hxb
  have hAy1 : Ay ∈ F.erase Ax := (mem_erase_iff_of_nodup hnd).mpr ⟨hne_xy.symm, hAy⟩
  have hpr3 : (F.erase Ax |>.erase Ay).Nodup ∧ EmptySetFree (F.erase Ax |>.erase Ay) ∧
      UnionClosed (F.erase Ax |>.erase Ay) ∧ HeightAtMost (F.erase Ax |>.erase Ay) h := by
    refine ⟨hpr_x.1.erase Ay, ?_, ?_, height_mono (fun _ z => ((mem_erase_iff_of_nodup hpr_x.1).mp z).2) hpr_x.2.2.2⟩
    · intro h0; exact hpr_x.2.1 ((mem_erase_iff_of_nodup hpr_x.1).mp h0).2
    · intro a ha b hb
      have ha' := (mem_erase_iff_of_nodup hpr_x.1).mp ha
      have hb' := (mem_erase_iff_of_nodup hpr_x.1).mp hb
      have hab1 := hpr_x.2.2.1 a ha'.2 b hb'.2
      apply (mem_erase_iff_of_nodup hpr_x.1).mpr
      refine ⟨?_, hab1⟩
      intro heq
      have hsub_a : subsetMask a Ay = true := by rw [← heq]; exact subsetMask_or_left a b
      have hsub_b : subsetMask b Ay = true := by rw [← heq]; exact subsetMask_or_right a b
      have haF := ((mem_erase_iff_of_nodup hnd).mp ha'.2).2
      have hbF := ((mem_erase_iff_of_nodup hnd).mp hb'.2).2
      have hy_or : memBit y a = true ∨ memBit y b = true := by
        have := congrArg (memBit y) heq
        rw [memBit_or, hyAy] at this
        cases ha_y : memBit y a <;> cases hb_y : memBit y b <;> simp [ha_y, hb_y] at this ⊢
      rcases hy_or with hya | hyb
      · exact hAy_no_sub a haF (strictSubsetMask_iff.mpr ⟨ha'.1, hsub_a⟩) hya
      · exact hAy_no_sub b hbF (strictSubsetMask_iff.mpr ⟨hb'.1, hsub_b⟩) hyb
  have hlen3 : (F.erase Ax |>.erase Ay).length = 2 * t - 2 := by
    have := length_erase_add_one hAy1
    have := length_erase_add_one hAx
    omega
  have hne3 : (F.erase Ax |>.erase Ay) ≠ [] := by
    intro hem; rw [hem, List.length_nil] at hlen3; omega
  have hmaj3 : HasStrictMajority (F.erase Ax |>.erase Ay) := Classical.byContradiction fun hnot => by
    have hce3 : IsCounterexample h (F.erase Ax |>.erase Ay) :=
      ⟨⟨hpr3.1, hne3, hpr3.2.1, hpr3.2.2.1⟩, hpr3.2.2.2, hnot⟩
    have hminL := hF.2.1 _ hce3
    omega
  obtain ⟨z, hz3⟩ := hmaj3
  have hfrz1 := freq_erase_add F Ax z hAx
  have hfrz2 := freq_erase_add (F.erase Ax) Ay z hAy1
  have hfz_t : freq F z = t := by
    have := hfx_le z
    omega
  have hz_not_Ax : memBit z Ax = false := by
    cases hb : memBit z Ax with
    | false => rfl
    | true => rw [hb] at hfrz1; simp only [↓reduceIte] at hfrz1; omega
  have hz_not_Ay : memBit z Ay = false := by
    cases hb : memBit z Ay with
    | false => rfl
    | true => rw [hb] at hfrz2; simp only [↓reduceIte] at hfrz2; omega
  have hxz : x ≠ z := fun heq => by rw [← heq, hxAx] at hz_not_Ax; cases hz_not_Ax
  have hyz : y ≠ z := fun heq => by rw [← heq, hyAy] at hz_not_Ay; cases hz_not_Ay
  have hxyz_sub : ∀ w ∈ [x, y, z], w ∈ maskElems (critMask F t) := by
    intro w hw
    rw [mem_maskElems, memBit_critMask_iff]
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨subsetMask_iff.mp (subset_unionAll hAx) _ hxAx, hfx_t⟩
    · rcases List.mem_cons.mp hw' with rfl | hw''
      · exact ⟨subsetMask_iff.mp (subset_unionAll hAy) _ hyAy, hfy_t⟩
      · simp only [List.mem_singleton] at hw''
        subst w
        have hz_pos : freq F z > 0 := by omega
        have hz_mem : F.filter (fun a => memBit z a) ≠ [] := by
          intro hem; unfold freq at hz_pos; rw [hem, List.length_nil] at hz_pos; omega
        obtain ⟨Az, hAz⟩ := List.exists_mem_of_ne_nil _ hz_mem
        have hAz' := List.mem_filter.mp hAz
        exact ⟨subsetMask_iff.mp (subset_unionAll hAz'.1) _ hAz'.2, hfz_t⟩
  have hnd3 : ([x, y, z] : List Nat).Nodup := by
    simp [hxy, hxz, hyz]
  have hcard3 := nodup_length_le_of_subset hnd3 hxyz_sub
  unfold maskCard
  refine ⟨t, ht2, ht_eq, hfx_le, by simpa using hcard3⟩

/-! ## Maximal Avoiding Sets `C_a` (Tian Lemma `Ca-properties`) -/

def maxAvoid (F : Family) (a : Nat) : Nat :=
  unionAll (F.filter (fun A => !memBit a A))

theorem avoidFilter_unionClosed {F : Family} (huc : UnionClosed F) (a : Nat) :
    UnionClosed (F.filter (fun A => !memBit a A)) := by
  intro x hx y hy
  have hx' := List.mem_filter.mp hx
  have hy' := List.mem_filter.mp hy
  refine List.mem_filter.mpr ⟨huc x hx'.1 y hy'.1, ?_⟩
  have h1 : memBit a x = false := by simpa using hx'.2
  have h2 : memBit a y = false := by simpa using hy'.2
  simp [memBit_or, h1, h2]

theorem avoidFilter_ne_nil_of_lt {F : Family} {a : Nat} (hlt : freq F a < F.length) :
    F.filter (fun A => !memBit a A) ≠ [] := by
  intro hem
  have hlen := freq_add_not_freq F a
  rw [hem, List.length_nil] at hlen
  omega

theorem maxAvoid_mem {F : Family} (huc : UnionClosed F) {a : Nat}
    (hlt : freq F a < F.length) :
    maxAvoid F a ∈ F := by
  have hne := avoidFilter_ne_nil_of_lt hlt
  have hmem := unionAll_mem hne (avoidFilter_unionClosed huc a)
  exact (List.mem_filter.mp hmem).1

theorem maxAvoid_avoid (F : Family) (a : Nat) :
    memBit a (maxAvoid F a) = false := by
  unfold maxAvoid
  cases h : memBit a (unionAll (F.filter (fun A => !memBit a A))) with
  | false => rfl
  | true =>
    exfalso
    rw [memBit_unionAll, List.any_eq_true] at h
    rcases h with ⟨A, hA, haA⟩
    have hA' := List.mem_filter.mp hA
    have h1 : memBit a A = false := by simpa using hA'.2
    rw [h1] at haA
    cases haA

theorem subset_maxAvoid {F : Family} {a A : Nat}
    (hA : A ∈ F) (hav : memBit a A = false) :
    subsetMask A (maxAvoid F a) = true := by
  apply subset_unionAll
  exact List.mem_filter.mpr ⟨hA, by simp [hav]⟩

theorem maxAvoid_ne_univ {F : Family} (_huc : UnionClosed F) {a : Nat}
    (haU : memBit a (unionAll F) = true) :
    maxAvoid F a ≠ unionAll F := by
  intro heq
  have h1 := maxAvoid_avoid F a
  rw [heq, haU] at h1
  cases h1

theorem maxAvoid_ne_of_ne {h : Nat} {F : Family} (hF : MinimalCounterexample h F)
    {a b : Nat} (haU : memBit a (unionAll F) = true) (hbU : memBit b (unionAll F) = true)
    (hne : a ≠ b) :
    maxAvoid F a ≠ maxAvoid F b := by
  intro heq
  obtain ⟨A, hA, hdiff⟩ := lem_separating hF haU hbU hne
  cases haA : memBit a A with
  | false =>
    have hsub := subset_maxAvoid hA haA
    rw [heq] at hsub
    have hbC := maxAvoid_avoid F b
    have hba : memBit b A = false := by
      cases hb : memBit b A with
      | false => rfl
      | true => rw [memBit_of_subsetMask hsub hb] at hbC; cases hbC
    exact hdiff (haA.trans hba.symm)
  | true =>
    have hbA : memBit b A = false := by
      cases hb : memBit b A with
      | false => rfl
      | true => exact False.elim (hdiff (haA.trans hb.symm))
    have hsub := subset_maxAvoid hA hbA
    rw [← heq] at hsub
    have haC := maxAvoid_avoid F a
    rw [memBit_of_subsetMask hsub haA] at haC
    cases haC

theorem crit_mem_maxAvoid {h : Nat} {F : Family} (hF : MinimalCounterexample h F)
    {t : Nat} (hle : ∀ w, freq F w ≤ t) (hlen : F.length = 2 * t)
    {x a : Nat} (hxU : memBit x (unionAll F) = true) (haU : memBit a (unionAll F) = true)
    (hfx : freq F x = t) (hne : x ≠ a) :
    memBit x (maxAvoid F a) = true := by
  exact Classical.byContradiction fun hx_not => by
    simp only [Bool.not_eq_true] at hx_not
    have hsub : ∀ A ∈ F.filter (fun A => !memBit a A),
        A ∈ F.filter (fun A => !memBit x A) := by
      intro A hA
      have hA' := List.mem_filter.mp hA
      have haA : memBit a A = false := by simpa using hA'.2
      have hsubC := subset_maxAvoid hA'.1 haA
      have hxA : memBit x A = false := by
        cases hxb : memBit x A with
        | false => rfl
        | true => rw [memBit_of_subsetMask hsubC hxb] at hx_not; cases hx_not
      exact List.mem_filter.mpr ⟨hA'.1, by simp [hxA]⟩
    have hlen_le := nodup_length_le_of_subset (hF.1.1.1.filter _) hsub
    have hsa := freq_add_not_freq F a
    have hsx := freq_add_not_freq F x
    have hfa := hle a
    have hlen_eq : (F.filter (fun A => !memBit a A)).length = (F.filter (fun A => !memBit x A)).length := by
      omega
    have hrev := eq_of_nodup_subset_length_eq (hF.1.1.1.filter _) (hF.1.1.1.filter _) hsub hlen_eq
    obtain ⟨B, hB, hdiff⟩ := lem_separating hF hxU haU hne
    cases haB : memBit a B with
    | false =>
      have := hsub B (List.mem_filter.mpr ⟨hB, by simp [haB]⟩)
      have hxB : memBit x B = false := by simpa using (List.mem_filter.mp this).2
      exact hdiff (hxB.trans haB.symm)
    | true =>
      cases hxB : memBit x B with
      | false =>
        have := hrev B (List.mem_filter.mpr ⟨hB, by simp [hxB]⟩)
        have haB' : memBit a B = false := by simpa using (List.mem_filter.mp this).2
        rw [haB] at haB'; cases haB'
      | true => exact hdiff (hxB.trans haB.symm)

/-! ## Hu Staircase and `t >= 2n - 1` (Tian Proposition `lower-bound`) -/

private theorem singleton_filter_length {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (p : α → Bool) {x : α} (hx : x ∈ L) (hpx : p x = true)
    (huniq : ∀ y ∈ L, p y = true → y = x) :
    (L.filter p).length = 1 := by
  have hall : ∀ y ∈ L.filter p, y = x := fun y hy => by
    have hy' := List.mem_filter.mp hy; exact huniq y hy'.1 hy'.2
  have hmem : x ∈ L.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
  have hndf := hnd.filter p
  match hL : L.filter p with
  | [] => rw [hL] at hmem; simp at hmem
  | [_] => simp
  | a :: b :: _ =>
    exfalso
    have ha := hall a (by rw [hL]; simp)
    have hb := hall b (by rw [hL]; simp)
    rw [hL] at hndf
    exact (List.nodup_cons.mp hndf).1 (by rw [ha, hb]; simp)

private theorem nodup_getElem_ne {α : Type} : ∀ {L : List α}, L.Nodup →
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] ≠ L[j]
  | _ :: _, hnd, 0, j + 1, _, hj, _ => fun heq => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact (List.nodup_cons.mp hnd).1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: _, hnd, i + 1, j + 1, hi, hj, _ =>
      nodup_getElem_ne (List.nodup_cons.mp hnd).2 i j
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

-- Hu domination theorem using idx < j pairwise order
theorem hu_domination_terminal {F : Family} (hnd : F.Nodup) (_huc : UnionClosed F)
    (_hle_freq : ∀ w, freq F w ≤ F.length / 2) (_hF4 : F.length ≥ 4)
    (hsep : ∀ x y, memBit x (unionAll F) = true → memBit y (unionAll F) = true → x ≠ y →
      ∃ a ∈ F, memBit x a ≠ memBit y a)
    (B : Family) (hB_nd : B.Nodup) (hBF : ∀ b ∈ B, b ∈ F)
    (us : List Nat) (hus_nd : us.Nodup)
    (hus_sub : ∀ u ∈ us, memBit u (unionAll F) = true)
    (hus_sorted : us.Pairwise (fun a b => decide (freq F a ≤ freq F b))) :
    ∀ idx : Nat, idx < us.length →
      ∃ k : Nat, ∃ _hk : k < us.length,
        freq B (us.getD idx 0) ≤ freq B (us.getD k 0) ∧
        (∀ j, j < us.length → j ≠ k → memBit (us.getD k 0) (maxAvoid F (us.getD j 0)) = true) := by
  have hlt_mem : ∀ i j, i < us.length → j < us.length → i < j →
      memBit (us.getD j 0) (maxAvoid F (us.getD i 0)) = true := by
    intro i j hi hj hij
    let ui := us[i]
    let uj := us[j]
    have hui_eq : us.getD i 0 = ui := by simp [List.getD_eq_getElem?_getD, hi, ui]
    have huj_eq : us.getD j 0 = uj := by simp [List.getD_eq_getElem?_getD, hj, uj]
    rw [hui_eq, huj_eq]
    have hui_U := hus_sub ui (List.getElem_mem hi)
    have huj_U := hus_sub uj (List.getElem_mem hj)
    have hne : ui ≠ uj := nodup_getElem_ne hus_nd i j hi hj hij
    have hpw := List.pairwise_iff_getElem.mp hus_sorted i j hi hj hij
    have hle_f : freq F ui ≤ freq F uj := decide_eq_true_eq.mp hpw
    exact Classical.byContradiction fun hmiss => by
      simp only [Bool.not_eq_true] at hmiss
      have hinc : ∀ a ∈ F, memBit uj a = true → memBit ui a = true := by
        intro a ha hja
        exact Classical.byContradiction fun hia => by
          simp only [Bool.not_eq_true] at hia
          have h1 := memBit_of_subsetMask (subset_maxAvoid ha hia) hja
          rw [hmiss] at h1
          cases h1
      have hsub : ∀ a ∈ F.filter (fun a => memBit uj a), a ∈ F.filter (fun a => memBit ui a) := by
        intro a ha
        have ha' := List.mem_filter.mp ha
        exact List.mem_filter.mpr ⟨ha'.1, hinc a ha'.1 ha'.2⟩
      have hlen_le := nodup_length_le_of_subset (hnd.filter _) hsub
      have heq_f : (F.filter (fun a => memBit uj a)).length = (F.filter (fun a => memBit ui a)).length := by
        unfold freq at hle_f; omega
      have hrev := eq_of_nodup_subset_length_eq (hnd.filter _) (hnd.filter _) hsub heq_f
      obtain ⟨a, haF, hdiff⟩ := hsep ui uj hui_U huj_U hne
      cases hau : memBit ui a with
      | false =>
        cases haj : memBit uj a with
        | false => exact hdiff (hau.trans haj.symm)
        | true =>
          have := hinc a haF haj
          rw [hau] at this; cases this
      | true =>
        have h1 := List.mem_filter.mp (hrev a (List.mem_filter.mpr ⟨haF, hau⟩))
        exact hdiff (hau.trans h1.2.symm)
  have hrec : ∀ rem idx : Nat, idx < us.length → us.length - idx ≤ rem →
      ∃ k : Nat, ∃ _hk : k < us.length,
        freq B (us.getD idx 0) ≤ freq B (us.getD k 0) ∧
        (∀ j, j < us.length → j ≠ k → memBit (us.getD k 0) (maxAvoid F (us.getD j 0)) = true) := by
    intro rem
    induction rem with
    | zero => intro idx hidx hle; omega
    | succ r ih =>
      intro idx hidx hle
      by_cases hall : ∀ j, j < us.length → idx < j →
          memBit (us.getD idx 0) (maxAvoid F (us.getD j 0)) = true
      · refine ⟨idx, hidx, Nat.le_refl _, ?_⟩
        intro j hj hjne
        by_cases hlt : idx < j
        · exact hall j hj hlt
        · exact hlt_mem j idx hj hidx (by omega)
      · have hex : ∃ j, j < us.length ∧ idx < j ∧
            memBit (us.getD idx 0) (maxAvoid F (us.getD j 0)) = false :=
          Classical.byContradiction fun hnone =>
            hall fun j hj hlt =>
              Classical.byContradiction fun hf => by
                have hfb : memBit (us.getD idx 0) (maxAvoid F (us.getD j 0)) = false := Bool.eq_false_iff.mpr hf
                exact hnone ⟨j, hj, hlt, hfb⟩
        rcases hex with ⟨j, hj, hij, hmiss⟩
        let ui := us.getD idx 0
        let uj := us.getD j 0
        have hincB : ∀ b ∈ B.filter (fun b => memBit ui b), b ∈ B.filter (fun b => memBit uj b) := by
          intro b hb
          have hb' := List.mem_filter.mp hb
          have hja : memBit uj b = true := Classical.byContradiction fun hfalse => by
            simp only [Bool.not_eq_true] at hfalse
            have := memBit_of_subsetMask (subset_maxAvoid (hBF b hb'.1) hfalse) hb'.2
            rw [hmiss] at this
            cases this
          exact List.mem_filter.mpr ⟨hb'.1, hja⟩
        have hfb_le : freq B ui ≤ freq B uj :=
          nodup_length_le_of_subset (hB_nd.filter _) hincB
        obtain ⟨k, hk, hfk, hk_all⟩ := ih j hj (by omega)
        exact ⟨k, hk, Nat.le_trans hfb_le hfk, hk_all⟩
  intro idx hidx
  exact hrec us.length idx hidx (by omega)

theorem prop_t_ge_2n_sub_1 {h : Nat} {F : Family} (hF : MinimalCounterexample h F) :
    ∀ t : Nat, F.length = 2 * t → t ≥ 2 * maskCard (unionAll F) - 1 := by
  intro t hlen
  have hnd := hF.1.1.1
  have hne := hF.1.1.2.1
  have hno := hF.1.1.2.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  have hmaj := hF.1.2.2
  obtain ⟨t0, ht2, hlen0, hle_f, hK3⟩ := lem_even_and_critical_three hF
  have ht_eq : t0 = t := by omega
  rw [ht_eq] at ht2 hlen0 hle_f hK3
  let U := unionAll F
  let n := maskCard U
  by_cases hn2 : n ≤ 1
  · exfalso
    have hK_le_U : maskCard (critMask F t) ≤ n := by
      apply maskCard_le_of_subset
      rw [subsetMask_iff]
      intro w hw
      exact (memBit_critMask_iff F t w).mp hw |>.1
    omega
  · have hK_pos : maskCard (critMask F t) ≥ 1 := by omega
    have hK_ne0 : critMask F t ≠ 0 := by
      intro h0; unfold maskCard at hK_pos; rw [h0] at hK_pos; simp [maskElems] at hK_pos
    cases hmsK : maskElems (critMask F t) with
    | nil =>
      have h0 : critMask F t = 0 := by
        apply mask_ext.mp; intro x; rw [memBit_zero]
        cases hb : memBit x (critMask F t) with
        | false => rfl
        | true => have hm := mem_maskElems.mpr hb; rw [hmsK] at hm; cases hm
      exact False.elim (hK_ne0 h0)
    | cons un _ =>
      have hun_K : memBit un (critMask F t) = true :=
        mem_maskElems.mp (by rw [hmsK]; simp)
      have hun_U : memBit un U = true := (memBit_critMask_iff F t un).mp hun_K |>.1
      have hun_f : freq F un = t := (memBit_critMask_iff F t un).mp hun_K |>.2
      let B := F.filter (fun A => !memBit un A)
      have hB_nd : B.Nodup := hnd.filter _
      have hB_sub : ∀ b ∈ B, b ∈ F := fun b hb => (List.mem_filter.mp hb).1
      have hB_len : B.length = t := by
        have := freq_add_not_freq F un
        dsimp only [B]; omega
      have hB_ne : B ≠ [] := by
        intro hem; rw [hem, List.length_nil] at hB_len; omega
      have hB_no : EmptySetFree B := fun h0 => hno (hB_sub 0 h0)
      have hB_uc : UnionClosed B := avoidFilter_unionClosed huc un
      have hB_H : HeightAtMost B h := height_mono hB_sub hH
      have hB_maj : HasStrictMajority B := Classical.byContradiction fun hnot => by
        have hce : IsCounterexample h B := ⟨⟨hB_nd, hB_ne, hB_no, hB_uc⟩, hB_H, hnot⟩
        have := hF.2.1 B hce
        omega
      obtain ⟨a0, ha0⟩ := hB_maj
      have ha0_pos : freq B a0 > 0 := by omega
      have hB_a0_ne : B.filter (fun m => memBit a0 m) ≠ [] := by
        intro hem; unfold freq at ha0_pos; rw [hem, List.length_nil] at ha0_pos; omega
      obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ hB_a0_ne
      have hb0' := List.mem_filter.mp hb0
      have ha0_U : memBit a0 U = true := subsetMask_iff.mp (subset_unionAll (hB_sub b0 hb0'.1)) a0 hb0'.2
      have ha0_ne : a0 ≠ un := by
        intro heq
        have hb0'' := List.mem_filter.mp hb0'.1
        have hb_av : memBit un b0 = false := by simpa using hb0''.2
        rw [heq, hb_av] at hb0'
        cases hb0'.2
      let R' := sdiffMask U (1 <<< un)
      let leF : Nat → Nat → Bool := fun x y => decide (freq F x ≤ freq F y)
      let us := sortByKey leF (maskElems R')
      have hus_nd : us.Nodup := by
        apply nodup_sortByKey
        exact maskElems_nodup R'
      have hus_sub : ∀ u ∈ us, memBit u U = true := by
        intro u hu
        rw [mem_sortByKey, mem_maskElems, memBit_sdiffMask] at hu
        exact (Bool.and_eq_true _ _).mp hu |>.1
      have hus_ne : ∀ u ∈ us, u ≠ un := by
        intro u hu heq
        rw [mem_sortByKey, mem_maskElems, memBit_sdiffMask, memBit_one_shiftLeft] at hu
        have := (Bool.and_eq_true _ _).mp hu |>.2
        simp [heq] at this
      have hus_len : us.length + 1 = n := by
        have hcardR : us.length = maskCard R' := by
          unfold maskCard
          exact nodup_length_eq_of_iff hus_nd (maskElems_nodup R') (fun y => mem_sortByKey leF (maskElems R') y)
        have h1 : subsetMask (1 <<< un) U = true := by
          rw [subsetMask_iff]; intro x hx; rw [memBit_one_shiftLeft] at hx; simp at hx; subst hx; exact hun_U
        have hc := maskCard_sdiff h1
        rw [maskCard_one_shiftLeft] at hc
        dsimp only [n, R'] at hcardR hc ⊢
        omega
      have ha0_mem : a0 ∈ us := by
        rw [mem_sortByKey, mem_maskElems, memBit_sdiffMask, memBit_one_shiftLeft]
        simp [ha0_U, ha0_ne]
      obtain ⟨idx0, hidx0, hid_eq⟩ : ∃ idx0 < us.length, us.getD idx0 0 = a0 := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ha0_mem
        exact ⟨k, hk, by rw [List.getD_eq_getElem?_getD]; simp [hk, hget]⟩
      have hus_sorted : us.Pairwise (fun a b => decide (freq F a ≤ freq F b)) := by
        apply pairwise_sortByKey leF
        · intro a b; dsimp [leF]; by_cases h1 : freq F a ≤ freq F b
          · exact Or.inl (by simp [h1])
          · exact Or.inr (by simp; omega)
        · intro a b c hab hbc; dsimp [leF] at *; simp only [decide_eq_true_eq] at hab hbc ⊢; omega
      have hle_freq : ∀ w, freq F w ≤ F.length / 2 := fun w => by have := hle_f w; omega
      obtain ⟨k, hk, hfk_B, hk_all⟩ := hu_domination_terminal hnd huc hle_freq (by omega)
        (fun x y hx hy hne => lem_separating hF hx hy hne) B hB_nd hB_sub us hus_nd hus_sub hus_sorted idx0 hidx0
      let uk := us.getD k 0
      rw [hid_eq] at hfk_B
      have huk_mem : uk ∈ us := by
        dsimp only [uk]; rw [List.getD_eq_getElem?_getD]; simp [hk, List.getElem_mem]
      have huk_U : memBit uk U = true := hus_sub uk huk_mem
      have huk_ne : uk ≠ un := hus_ne uk huk_mem
      let S := U :: us.map (maxAvoid F)
      have hS_sub : ∀ s ∈ S, s ∈ F := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact unionAll_mem hne huc
        · rw [List.mem_map] at hs'
          rcases hs' with ⟨u, hu, rfl⟩
          have huf : freq F u < F.length := by have := hle_f u; omega
          exact maxAvoid_mem huc huf
      have hS_nd : S.Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hin
          rw [List.mem_map] at hin
          rcases hin with ⟨u, hu, heq⟩
          exact maxAvoid_ne_univ huc (hus_sub u hu) heq
        · apply nodup_map_of_injOn hus_nd
          intro u1 hu1 u2 hu2 heq
          exact Classical.byContradiction fun hne12 =>
            maxAvoid_ne_of_ne hF (hus_sub u1 hu1) (hus_sub u2 hu2) hne12 heq
      have hS_in_Fun : ∀ s ∈ S, memBit un s = true := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hun_U
        · rw [List.mem_map] at hs'
          rcases hs' with ⟨u, hu, rfl⟩
          exact crit_mem_maxAvoid hF hle_f hlen hun_U (hus_sub u hu) hun_f (hus_ne u hu).symm
      have hS_uk : (S.filter (fun s => memBit uk s)).length ≥ n - 1 := by
        have hsub_S' : ∀ u ∈ us.filter (fun u => u != uk), maxAvoid F u ∈ S.filter (fun s => memBit uk s) := by
          intro u hu
          have hu' := List.mem_filter.mp hu
          have hui : u ∈ us := hu'.1
          obtain ⟨j, hj, hju⟩ : ∃ j < us.length, us.getD j 0 = u := by
            obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hui
            exact ⟨m, hm, by rw [List.getD_eq_getElem?_getD]; simp [hm, hget]⟩
          have hjk : j ≠ k := by
            intro heq; subst heq
            have hne_uk : (u == uk) = false := by simpa using hu'.2
            dsimp only [uk] at hne_uk
            rw [← hju] at hne_uk
            simp at hne_uk
          have hm1 : maxAvoid F u ∈ S := List.mem_cons_of_mem U (List.mem_map.mpr ⟨u, hui, rfl⟩)
          have hm2 : memBit uk (maxAvoid F u) = true := by
            rw [← hju]; exact hk_all j hj hjk
          exact List.mem_filter.mpr ⟨hm1, hm2⟩
        have h1 : (U :: (us.filter (fun u => u != uk)).map (maxAvoid F)).length ≤ (S.filter (fun s => memBit uk s)).length := by
          apply nodup_length_le_of_subset
          · rw [List.nodup_cons]
            refine ⟨?_, nodup_map_of_injOn (hus_nd.filter _) ?_⟩
            · intro hin; rw [List.mem_map] at hin; rcases hin with ⟨u, hu, heq⟩
              exact maxAvoid_ne_univ huc (hus_sub u (List.mem_filter.mp hu).1) heq
            · intro u1 hu1 u2 hu2 heq
              exact Classical.byContradiction fun hne12 =>
                maxAvoid_ne_of_ne hF (hus_sub u1 (List.mem_filter.mp hu1).1) (hus_sub u2 (List.mem_filter.mp hu2).1) hne12 heq
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact List.mem_filter.mpr ⟨by simp [S], huk_U⟩
            · rw [List.mem_map] at hs'
              rcases hs' with ⟨u, hu, rfl⟩
              exact hsub_S' u hu
        have hlen_us' : (us.filter (fun u => u != uk)).length + 1 ≥ us.length := by
          have _ := filter_ne_length_lt us huk_mem
          have hsp := length_filter_add_not us (fun u => u != uk)
          have h1s : (us.filter (fun u => !(u != uk))).length = 1 :=
            singleton_filter_length hus_nd (fun u => !(u != uk)) huk_mem (by simp)
              (fun u _ hu => by simpa using hu)
          omega
        simp only [List.length_cons, List.length_map] at h1
        omega
      -- B.filter (memBit uk) and S.filter (memBit uk) are disjoint subfamilies of F.filter (memBit uk)
      have hdisj : (B.filter (fun b => memBit uk b)).length + (S.filter (fun s => memBit uk s)).length ≤ freq F uk := by
        have hsub_all : ∀ a ∈ B.filter (fun b => memBit uk b) ++ S.filter (fun s => memBit uk s),
            a ∈ F.filter (fun a => memBit uk a) := by
          intro a ha
          rcases List.mem_append.mp ha with hb | hs
          · have hb' := List.mem_filter.mp hb
            exact List.mem_filter.mpr ⟨hB_sub a hb'.1, hb'.2⟩
          · have hs' := List.mem_filter.mp hs
            exact List.mem_filter.mpr ⟨hS_sub a hs'.1, hs'.2⟩
        have hnd_app : (B.filter (fun b => memBit uk b) ++ S.filter (fun s => memBit uk s)).Nodup := by
          rw [List.nodup_append]
          refine ⟨hB_nd.filter _, hS_nd.filter _, ?_⟩
          intro x hxB y hyS heq
          subst heq
          have hxB' := List.mem_filter.mp (List.mem_filter.mp hxB).1
          have hyS' := hS_in_Fun x (List.mem_filter.mp hyS).1
          have hxu : memBit un x = false := by simpa using hxB'.2
          rw [hxu] at hyS'
          cases hyS'
        have := nodup_length_le_of_subset hnd_app hsub_all
        rw [List.length_append] at this
        exact this
      have hfuk_le := hle_f uk
      dsimp only [uk] at hS_uk hdisj hfuk_le
      unfold freq at ha0 hfk_B hdisj hfuk_le
      dsimp only [n, U] at hS_uk ⊢
      omega

/-! ## Critical Pair Parity and Height-2 Extremal Lemma -/

theorem lem_pair_parity {h : Nat} {F : Family} (hF : MinimalCounterexample h F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxU : memBit x (unionAll F) = true) (hyU : memBit y (unionAll F) = true)
    (hfx : freq F x = t) (hfy : freq F y = t) (hne : x ≠ y) :
    let n00 := (F.filter (fun A => !memBit x A && !memBit y A)).length
    let n11 := (F.filter (fun A => memBit x A && memBit y A)).length
    let n10 := (F.filter (fun A => memBit x A && !memBit y A)).length
    let n01 := (F.filter (fun A => !memBit x A && memBit y A)).length
    n00 = n11 ∧ n10 = n01 ∧ n10 = t - n00 ∧ n11 ≥ maskCard (unionAll F) - 1 ∧ n10 ≥ 1 := by
  intro n00 n11 n10 n01
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hx_part : n10 + n11 = t := by
    have hp := length_filter_add_not (F.filter (fun A => memBit x A)) (fun A => memBit y A)
    rw [List.filter_filter, List.filter_filter] at hp
    have heq1 : F.filter (fun A => memBit y A && memBit x A) = F.filter (fun A => memBit x A && memBit y A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    have heq2 : F.filter (fun A => !memBit y A && memBit x A) = F.filter (fun A => memBit x A && !memBit y A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    rw [heq1, heq2] at hp
    have : (F.filter (fun A => memBit x A)).length = t := hfx
    dsimp only [n10, n11]
    omega
  have hy_part : n01 + n11 = t := by
    have hp := length_filter_add_not (F.filter (fun A => memBit y A)) (fun A => memBit x A)
    rw [List.filter_filter, List.filter_filter] at hp
    have : (F.filter (fun A => memBit y A)).length = t := hfy
    dsimp only [n01, n11]
    omega
  have h0_part : n00 + n01 = t := by
    have hnx := freq_add_not_freq F x
    have hp := length_filter_add_not (F.filter (fun A => !memBit x A)) (fun A => memBit y A)
    rw [List.filter_filter, List.filter_filter] at hp
    have h1 : F.filter (fun A => memBit y A && !memBit x A) = F.filter (fun A => !memBit x A && memBit y A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    have h2 : F.filter (fun A => !memBit y A && !memBit x A) = F.filter (fun A => !memBit x A && !memBit y A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    rw [h1, h2] at hp
    have hfx' : (F.filter (fun A => memBit x A)).length = t := hfx
    unfold freq at hnx
    dsimp only [n00, n01]
    omega
  have hn00_eq : n00 = n11 := by omega
  have hn10_eq : n10 = n01 := by omega
  have hn10_t : n10 = t - n00 := by omega
  have hn10_ge1 : n10 ≥ 1 := by
    obtain ⟨A, hA, hdiff⟩ := lem_separating hF hxU hyU hne
    cases hxA : memBit x A <;> cases hyA : memBit y A
    · exact False.elim (hdiff (hxA.trans hyA.symm))
    · have h01_pos : n01 ≥ 1 := by
        have hmem : A ∈ F.filter (fun A => !memBit x A && memBit y A) :=
          List.mem_filter.mpr ⟨hA, by simp [hxA, hyA]⟩
        exact List.length_pos_of_mem hmem
      omega
    · have h10_pos : n10 ≥ 1 := by
        have hmem : A ∈ F.filter (fun A => memBit x A && !memBit y A) :=
          List.mem_filter.mpr ⟨hA, by simp [hxA, hyA]⟩
        exact List.length_pos_of_mem hmem
      exact h10_pos
    · exact False.elim (hdiff (hxA.trans hyA.symm))
  have hn11_ge : n11 ≥ maskCard (unionAll F) - 1 := by
    let U := unionAll F
    let Rxy := sdiffMask U ((1 <<< x) ||| (1 <<< y))
    let witnesses := U :: (maskElems Rxy).map (maxAvoid F)
    have hsub_w : ∀ a ∈ witnesses, a ∈ F.filter (fun A => memBit x A && memBit y A) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact List.mem_filter.mpr ⟨unionAll_mem hneF huc, by simp [U, hxU, hyU]⟩
      · rw [List.mem_map] at ha'
        rcases ha' with ⟨u, hu, rfl⟩
        rw [mem_maskElems, memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hu
        have hu' := (Bool.and_eq_true _ _).mp hu
        have hux : u ≠ x := by
          intro h; subst h; simp at hu'
        have huy : u ≠ y := by
          intro h; subst h; simp at hu'
        have huf : freq F u < F.length := by have := hle u; omega
        have hmem := maxAvoid_mem huc huf
        have hxC := crit_mem_maxAvoid hF hle hlen hxU hu'.1 hfx hux.symm
        have hyC := crit_mem_maxAvoid hF hle hlen hyU hu'.1 hfy huy.symm
        exact List.mem_filter.mpr ⟨hmem, by simp [hxC, hyC]⟩
    have hnd_w : witnesses.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hin; rw [List.mem_map] at hin; rcases hin with ⟨u, hu, heq⟩
        rw [mem_maskElems, memBit_sdiffMask] at hu
        exact maxAvoid_ne_univ huc ((Bool.and_eq_true _ _).mp hu).1 heq
      · apply nodup_map_of_injOn (maskElems_nodup Rxy)
        intro u1 hu1 u2 hu2 heq
        rw [mem_maskElems, memBit_sdiffMask] at hu1 hu2
        exact Classical.byContradiction fun hne12 =>
          maxAvoid_ne_of_ne hF ((Bool.and_eq_true _ _).mp hu1).1 ((Bool.and_eq_true _ _).mp hu2).1 hne12 heq
    have hlen_le := nodup_length_le_of_subset hnd_w hsub_w
    have hcard_Rxy : maskCard Rxy ≥ maskCard U - 2 := by
      have hcard_pair : maskCard ((1 <<< x) ||| (1 <<< y)) = 2 := by
        have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
          apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
          by_cases hzx : z = x
          · subst hzx; simp [hne]
          · simp [hzx]
        rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft]
      have hg := maskCard_sdiff_general U ((1 <<< x) ||| (1 <<< y))
      have hle2 : maskCard (U &&& ((1 <<< x) ||| (1 <<< y))) ≤ maskCard ((1 <<< x) ||| (1 <<< y)) :=
        maskCard_le_of_subset (subsetMask_and_right _ _)
      dsimp only [Rxy]
      omega
    simp only [witnesses, List.length_cons, List.length_map] at hlen_le
    dsimp only [n11, U] at hlen_le hcard_Rxy ⊢
    unfold maskCard at hcard_Rxy ⊢
    omega
  exact ⟨hn00_eq, hn10_eq, hn10_t, hn11_ge, hn10_ge1⟩

private theorem sdiffMask_or_eq_and (T A B : Nat) :
    sdiffMask T (A ||| B) = (sdiffMask T A &&& sdiffMask T B) := by
  apply mask_ext.mp; intro x
  rw [memBit_and, memBit_sdiffMask, memBit_sdiffMask, memBit_sdiffMask, memBit_or]
  cases memBit x T <;> cases memBit x A <;> cases memBit x B <;> rfl

theorem h2_proper_complements_disjoint {G : Family} (_hnd : G.Nodup) (hne : G ≠ [])
    (huc : UnionClosed G) (hh2 : HeightAtMost G 2) :
    let T := unionAll G
    let P := G.filter (fun A => A != T)
    ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ((sdiffMask T A) &&& (sdiffMask T B)) = 0 := by
  intro T P A hA B hB hneAB
  have hT : T ∈ G := unionAll_mem hne huc
  have hA' := (List.mem_filter.mp hA).1
  have hB' := (List.mem_filter.mp hB).1
  have hAB_mem : (A ||| B) ∈ G := huc A hA' B hB'
  have hAB_eqT : (A ||| B) = T := Classical.byContradiction fun hneT => by
    have hst_T : strictSubsetMask (A ||| B) T = true :=
      strictSubsetMask_iff.mpr ⟨hneT, subset_unionAll hAB_mem⟩
    have hex : ∃ C ∈ G, strictSubsetMask C (A ||| B) = true := by
      by_cases h1 : A = A ||| B
      · refine ⟨B, hB', strictSubsetMask_iff.mpr ⟨fun heq => hneAB (h1.trans heq.symm), subsetMask_or_right A B⟩⟩
      · exact ⟨A, hA', strictSubsetMask_iff.mpr ⟨h1, subsetMask_or_left A B⟩⟩
    rcases hex with ⟨C, hC, hst_C⟩
    have hch : StrictChain [C, A ||| B, T] :=
      StrictChain.cons hst_C (StrictChain.cons hst_T (StrictChain.singleton T))
    have hlen3 := hh2 [C, A ||| B, T] (fun m hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hC
      · rcases List.mem_cons.mp hm' with rfl | hm''
        · exact hAB_mem
        · simp only [List.mem_singleton] at hm''; rw [hm'']; exact hT) hch
    simp at hlen3
  rw [← sdiffMask_or_eq_and, hAB_eqT]
  apply mask_ext.mp; intro x; rw [memBit_sdiffMask, memBit_zero]; cases memBit x T <;> rfl

theorem lem_h2_count {G : Family} (hnd : G.Nodup) (hne : G ≠ []) (huc : UnionClosed G)
    (hh2 : HeightAtMost G 2) :
    G.length ≤ maskCard (unionAll G) + 1 := by
  let T := unionAll G
  have hT : T ∈ G := unionAll_mem hne huc
  let P := G.filter (fun A => A != T)
  have hsplit : G.length = P.length + 1 := by
    have hs := length_filter_add_not G (fun A => A != T)
    have h1 : (G.filter (fun A => !(A != T))).length = 1 := by
      have hall : ∀ A ∈ G.filter (fun A => !(A != T)), A = T := fun A hA => by
        have := (List.mem_filter.mp hA).2; simpa using this
      have hmem : T ∈ G.filter (fun A => !(A != T)) := List.mem_filter.mpr ⟨hT, by simp⟩
      have hndf := hnd.filter (fun A => !(A != T))
      match hL : G.filter (fun A => !(A != T)) with
      | [] => rw [hL] at hmem; simp at hmem
      | [_] => simp
      | a :: b :: _ =>
        exfalso
        have ha := hall a (by rw [hL]; simp)
        have hb := hall b (by rw [hL]; simp)
        rw [hL] at hndf
        exact (List.nodup_cons.mp hndf).1 (by rw [ha, hb]; simp)
    have hP_eq : G.filter (fun A => A != T) = P := rfl
    rw [hP_eq] at hs
    omega
  let Cs := P.map (sdiffMask T)
  have hinj_C : ∀ A ∈ P, ∀ B ∈ P, sdiffMask T A = sdiffMask T B → A = B := by
    intro A hA B hB heq
    have hsubA : subsetMask A T = true := subset_unionAll (List.mem_filter.mp hA).1
    have hsubB : subsetMask B T = true := subset_unionAll (List.mem_filter.mp hB).1
    apply mask_ext.mp; intro x
    have hbit := congrArg (memBit x) heq
    rw [memBit_sdiffMask, memBit_sdiffMask] at hbit
    by_cases hxT : memBit x T = true
    · cases hxA : memBit x A <;> cases hxB : memBit x B <;> simp [hxT, hxA, hxB] at hbit ⊢
    · have hxa : memBit x A = false := by
        cases h : memBit x A with | false => rfl | true => exact False.elim (hxT (subsetMask_iff.mp hsubA x h))
      have hxb : memBit x B = false := by
        cases h : memBit x B with | false => rfl | true => exact False.elim (hxT (subsetMask_iff.mp hsubB x h))
      rw [hxa, hxb]
  have hCs_nd : Cs.Nodup := nodup_map_of_injOn (hnd.filter _) hinj_C
  have hCs_ne0 : ∀ d ∈ Cs, d ≠ 0 := by
    intro d hd h0
    rw [List.mem_map] at hd
    rcases hd with ⟨A, hA, rfl⟩
    have hA' := List.mem_filter.mp hA
    have hsub : subsetMask A T = true := subset_unionAll hA'.1
    have heqT : T = A := subsetMask_antisymm (by
      rw [subsetMask_iff]; intro x hxT
      exact Classical.byContradiction fun hxA => by
        simp only [Bool.not_eq_true] at hxA
        have hb : memBit x (sdiffMask T A) = true := by rw [memBit_sdiffMask]; simp [hxT, hxA]
        rw [h0, memBit_zero] at hb; cases hb) hsub
    have hneT : (A != T) = true := hA'.2
    simp [heqT] at hneT
  have hCs_sub : ∀ d ∈ Cs, subsetMask d T = true := by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨A, _, rfl⟩; exact subsetMask_sdiff_left T A
  have hCs_disj : ∀ a ∈ Cs, ∀ b ∈ Cs, a ≠ b → (a &&& b) = 0 := by
    intro a ha b hb hne_ab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨A, hA, rfl⟩
    rcases hb with ⟨B, hB, rfl⟩
    have hneAB : A ≠ B := fun h => hne_ab (by subst h; rfl)
    exact h2_proper_complements_disjoint hnd hne huc hh2 A hA B hB hneAB
  have hle := pairwise_disjoint_masks_le Cs T hCs_nd hCs_ne0 hCs_sub hCs_disj
  simp only [Cs, List.length_map] at hle
  dsimp only [T] at hle ⊢
  omega

theorem lem_h2_extremal_eq {G : Family} (hnd : G.Nodup) (hne : G ≠ []) (huc : UnionClosed G)
    (hh2 : HeightAtMost G 2) (hfull : G.length = maskCard (unionAll G) + 1) :
    ∀ A ∈ G, A = unionAll G ∨ ∃ a : Nat, memBit a (unionAll G) = true ∧ A = sdiffMask (unionAll G) (1 <<< a) := by
  let T := unionAll G
  have hT : T ∈ G := unionAll_mem hne huc
  let P := G.filter (fun A => A != T)
  have hsplit : G.length = P.length + 1 := by
    have hs := length_filter_add_not G (fun A => A != T)
    have h1 : (G.filter (fun A => !(A != T))).length = 1 := by
      have hall : ∀ A ∈ G.filter (fun A => !(A != T)), A = T := fun A hA => by
        have := (List.mem_filter.mp hA).2; simpa using this
      have hmem : T ∈ G.filter (fun A => !(A != T)) := List.mem_filter.mpr ⟨hT, by simp⟩
      have hndf := hnd.filter (fun A => !(A != T))
      match hL : G.filter (fun A => !(A != T)) with
      | [] => rw [hL] at hmem; simp at hmem
      | [_] => simp
      | a :: b :: _ =>
        exfalso
        have ha := hall a (by rw [hL]; simp)
        have hb := hall b (by rw [hL]; simp)
        rw [hL] at hndf
        exact (List.nodup_cons.mp hndf).1 (by rw [ha, hb]; simp)
    have hP_eq : G.filter (fun A => A != T) = P := rfl
    rw [hP_eq] at hs
    omega
  let Cs := P.map (sdiffMask T)
  have hinj_C : ∀ A ∈ P, ∀ B ∈ P, sdiffMask T A = sdiffMask T B → A = B := by
    intro A hA B hB heq
    have hsubA : subsetMask A T = true := subset_unionAll (List.mem_filter.mp hA).1
    have hsubB : subsetMask B T = true := subset_unionAll (List.mem_filter.mp hB).1
    apply mask_ext.mp; intro x
    have hbit := congrArg (memBit x) heq
    rw [memBit_sdiffMask, memBit_sdiffMask] at hbit
    by_cases hxT : memBit x T = true
    · cases hxA : memBit x A <;> cases hxB : memBit x B <;> simp [hxT, hxA, hxB] at hbit ⊢
    · have hxa : memBit x A = false := by
        cases h : memBit x A with | false => rfl | true => exact False.elim (hxT (subsetMask_iff.mp hsubA x h))
      have hxb : memBit x B = false := by
        cases h : memBit x B with | false => rfl | true => exact False.elim (hxT (subsetMask_iff.mp hsubB x h))
      rw [hxa, hxb]
  have hCs_nd : Cs.Nodup := nodup_map_of_injOn (hnd.filter _) hinj_C
  have hCs_ne0 : ∀ d ∈ Cs, d ≠ 0 := by
    intro d hd h0; rw [List.mem_map] at hd; rcases hd with ⟨A, hA, rfl⟩
    have hA' := List.mem_filter.mp hA
    have hsub : subsetMask A T = true := subset_unionAll hA'.1
    have heqT : T = A := subsetMask_antisymm (by
      rw [subsetMask_iff]; intro x hxT
      exact Classical.byContradiction fun hxA => by
        simp only [Bool.not_eq_true] at hxA
        have hb : memBit x (sdiffMask T A) = true := by rw [memBit_sdiffMask]; simp [hxT, hxA]
        rw [h0, memBit_zero] at hb; cases hb) hsub
    have hneT : (A != T) = true := hA'.2
    simp [heqT] at hneT
  have hCs_sub : ∀ d ∈ Cs, subsetMask d T = true := by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨A, _, rfl⟩; exact subsetMask_sdiff_left T A
  have hCs_disj : ∀ a ∈ Cs, ∀ b ∈ Cs, a ≠ b → (a &&& b) = 0 := by
    intro a ha b hb hne_ab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨A, hA, rfl⟩
    rcases hb with ⟨B, hB, rfl⟩
    exact h2_proper_complements_disjoint hnd hne huc hh2 A hA B hB (fun h => hne_ab (by subst h; rfl))
  have hsum := pairwise_disjoint_masks_sum_le Cs T hCs_nd hCs_sub hCs_disj
  have hlenCs : Cs.length = maskCard T := by
    simp only [Cs, List.length_map]
    change G.length = maskCard T + 1 at hfull
    omega
  have hall1 := all_maskCard_eq_one_of_disjoint_sum_eq hCs_ne0 hlenCs hsum
  intro A hAG
  by_cases hAT : A = T
  · exact Or.inl hAT
  · refine Or.inr ?_
    have hAP : A ∈ P := List.mem_filter.mpr ⟨hAG, by simp [hAT]⟩
    have hd_mem : sdiffMask T A ∈ Cs := List.mem_map.mpr ⟨A, hAP, rfl⟩
    have hd1 : maskCard (sdiffMask T A) = 1 := hall1 (sdiffMask T A) hd_mem
    cases hms : maskElems (sdiffMask T A) with
    | nil => unfold maskCard at hd1; rw [hms] at hd1; simp at hd1
    | cons a rest =>
      have hrest : rest = [] := by
        unfold maskCard at hd1; rw [hms] at hd1; simp at hd1
        exact hd1
      subst hrest
      have ha_mem : memBit a (sdiffMask T A) = true := mem_maskElems.mp (by rw [hms]; simp)
      rw [memBit_sdiffMask] at ha_mem
      have ha' := (Bool.and_eq_true _ _).mp ha_mem
      have haT : memBit a T = true := ha'.1
      have hd_eq : sdiffMask T A = 1 <<< a := by
        apply mask_ext.mp; intro z
        rw [memBit_one_shiftLeft]
        by_cases hza : z = a
        · subst hza; rw [memBit_sdiffMask, ha'.1, ha'.2]; simp
        · simp only [beq_false_of_ne hza]
          cases hz : memBit z (sdiffMask T A) with
          | false => rfl
          | true =>
            have hzm := mem_maskElems.mpr hz
            rw [hms, List.mem_singleton] at hzm
            exact False.elim (hza hzm)
      have hsubA : subsetMask A T = true := subset_unionAll hAG
      refine ⟨a, haT, ?_⟩
      apply mask_ext.mp; intro z
      rw [memBit_sdiffMask, memBit_one_shiftLeft]
      have hd_z := congrArg (memBit z) hd_eq
      rw [memBit_sdiffMask, memBit_one_shiftLeft] at hd_z
      by_cases hza : z = a
      · subst hza
        simp only [beq_self_eq_true, Bool.not_true, Bool.and_false]
        rw [haT, Bool.true_and] at hd_z
        simp at hd_z
        cases hzA : memBit z A with
        | false => rfl
        | true => rw [hzA] at hd_z; cases hd_z
      · simp only [beq_false_of_ne hza, Bool.not_false, Bool.and_true]
        by_cases hzT : memBit z T = true
        · rw [hzT, Bool.true_and, beq_false_of_ne hza] at hd_z
          rw [hzT]
          cases hzA : memBit z A with
          | true => rfl
          | false => rw [hzA] at hd_z; cases hd_z
        · simp only [Bool.not_eq_true] at hzT
          rw [hzT]
          cases hzA : memBit z A with
          | false => rfl
          | true => exact False.elim (by have := subsetMask_iff.mp hsubA z hzA; rw [hzT] at this; cases this)

/-! ## Tian's Height-4 Theorem (Theorem 1.1 & Corollary 1.2) -/

theorem thm_tian_height4 (F : Family) (hnd : F.Nodup) (hne : F ≠ [])
    (hno : EmptySetFree F) (huc : UnionClosed F) (hh4 : HeightAtMost F 4) :
    HasStrictMajority F := by
  exact Classical.byContradiction fun hnot => by
    have hce : IsCounterexample 4 F := ⟨⟨hnd, hne, hno, huc⟩, hh4, hnot⟩
    obtain ⟨M, hM⟩ := exists_minimal_counterexample 4 F hce
    obtain ⟨t, _ht2, hlen, hle, hK3⟩ := lem_even_and_critical_three hM
    have ht_lb := prop_t_ge_2n_sub_1 hM t hlen
    let U := unionAll M
    let n := maskCard U
    let K := critMask M t
    have hM_nd := hM.1.1.1
    have hM_ne := hM.1.1.2.1
    have hM_uc := hM.1.1.2.2.2
    have hM_H := hM.1.2.1
    have hms_len : (maskElems K).length ≥ 3 := hK3
    obtain ⟨x, y, z, rest, hms⟩ : ∃ x y z rest, maskElems K = x :: y :: z :: rest := by
      cases hL : maskElems K with
      | nil => rw [hL] at hms_len; simp at hms_len
      | cons a l1 => cases l1 with
        | nil => rw [hL] at hms_len; simp at hms_len
        | cons b l2 => cases l2 with
          | nil => rw [hL] at hms_len; simp at hms_len
          | cons c rest => exact ⟨a, b, c, rest, rfl⟩
    have hms_nd : (maskElems K).Nodup := maskElems_nodup K
    rw [hms] at hms_nd
    have hxy : x ≠ y := by
      have := (List.nodup_cons.mp hms_nd).1
      intro h; apply this; subst h; simp
    have hxz : x ≠ z := by
      have := (List.nodup_cons.mp hms_nd).1
      intro h; apply this; subst h; simp
    have hyz : y ≠ z := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp hms_nd).2).1
      intro h; apply this; subst h; simp
    have hxK : memBit x K = true := mem_maskElems.mp (by rw [hms]; simp)
    have hyK : memBit y K = true := mem_maskElems.mp (by rw [hms]; simp)
    have hzK : memBit z K = true := mem_maskElems.mp (by rw [hms]; simp)
    have ⟨hxU, hfx⟩ := (memBit_critMask_iff M t x).mp hxK
    have ⟨hyU, hfy⟩ := (memBit_critMask_iff M t y).mp hyK
    have ⟨hzU, hfz⟩ := (memBit_critMask_iff M t z).mp hzK
    have hn3 : n ≥ 3 := by
      have hsub_xyz : ∀ w ∈ [x, y, z], w ∈ maskElems U := fun w hw => by
        rw [mem_maskElems]
        rcases List.mem_cons.mp hw with rfl | h1'
        · exact hxU
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hyU
          · simp at h2'; subst h2'; exact hzU
      exact nodup_length_le_of_subset (by simp [hxy, hxz, hyz]) hsub_xyz
    have hpair_exact : ∀ a b : Nat, memBit a U = true → memBit b U = true →
        freq M a = t → freq M b = t → a ≠ b →
        (M.filter (fun A => !memBit a A && !memBit b A)).length = n - 1 ∧
        (M.filter (fun A => memBit a A && memBit b A)).length = n - 1 ∧
        (∀ u, memBit u (sdiffMask U ((1 <<< a) ||| (1 <<< b))) = true →
          sdiffMask (sdiffMask U ((1 <<< a) ||| (1 <<< b))) (1 <<< u) ∈ M) ∧
        (∀ A ∈ M, !memBit a A && !memBit b A = true →
          A = sdiffMask U ((1 <<< a) ||| (1 <<< b)) ∨
          ∃ u, memBit u (sdiffMask U ((1 <<< a) ||| (1 <<< b))) = true ∧
            A = sdiffMask (sdiffMask U ((1 <<< a) ||| (1 <<< b))) (1 <<< u)) ∧
        (∀ A ∈ M, memBit a A && memBit b A = true →
          A = U ∨ ∃ u, memBit u (sdiffMask U ((1 <<< a) ||| (1 <<< b))) = true ∧ A = maxAvoid M u) := by
      intro a b haU hbU hfa hfb hab
      have hpar := lem_pair_parity hM hlen hle haU hbU hfa hfb hab
      dsimp only at hpar
      let G := M.filter (fun A => !memBit a A && !memBit b A)
      have hG_nd : G.Nodup := hM_nd.filter _
      have hG_ge : G.length ≥ n - 1 := by
        have h1 : (M.filter (fun A => !memBit a A && !memBit b A)).length =
            (M.filter (fun A => memBit a A && memBit b A)).length := hpar.1
        change G.length = (M.filter (fun A => memBit a A && memBit b A)).length at h1
        have h2 := hpar.2.2.2.1
        change (M.filter (fun A => memBit a A && memBit b A)).length ≥ maskCard (unionAll M) - 1 at h2
        dsimp only [n, U] at h2 ⊢
        omega
      have hG_ne : G ≠ [] := by
        intro hem; rw [hem, List.length_nil] at hG_ge; omega
      have hG_uc : UnionClosed G := by
        intro u hu v hv
        have hu' := List.mem_filter.mp hu
        have hv' := List.mem_filter.mp hv
        simp only [Bool.and_eq_true] at hu' hv'
        have hua : memBit a u = false := by simpa using hu'.2.1
        have hub : memBit b u = false := by simpa using hu'.2.2
        have hva : memBit a v = false := by simpa using hv'.2.1
        have hvb : memBit b v = false := by simpa using hv'.2.2
        refine List.mem_filter.mpr ⟨hM_uc u hu'.1 v hv'.1, ?_⟩
        simp [memBit_or, hua, hub, hva, hvb]
      have hG_H2 : HeightAtMost G 2 := by
        intro c hc hch
        exact Classical.byContradiction fun hgt => by
          have hlen3 : c.length ≥ 3 := by omega
          have hC_mem := maxAvoid_mem hM_uc (show freq M a < M.length by omega)
          have hbC := crit_mem_maxAvoid hM hle hlen hbU haU hfb hab.symm
          have hCU_st : strictSubsetMask (maxAvoid M a) U = true :=
            strictSubsetMask_iff.mpr ⟨maxAvoid_ne_univ hM_uc haU, subset_unionAll hC_mem⟩
          have hc_last : ∀ A ∈ c, strictSubsetMask A (maxAvoid M a) = true := fun A hAc => by
            have hAM := List.mem_filter.mp (hc A hAc)
            simp only [Bool.and_eq_true] at hAM
            have hAa : memBit a A = false := by simpa using hAM.2.1
            have hAb : memBit b A = false := by simpa using hAM.2.2
            have hsub := subset_maxAvoid hAM.1 hAa
            have hne : A ≠ maxAvoid M a := fun heq => by
              rw [← heq, hAb] at hbC; cases hbC
            exact strictSubsetMask_iff.mpr ⟨hne, hsub⟩
          have hch' : StrictChain (c ++ [maxAvoid M a, U]) := by
            clear hpar hgt hlen3 hG_nd hG_ne hG_uc hG_ge
            induction hch with
            | nil => exact StrictChain.cons hCU_st (StrictChain.singleton U)
            | singleton =>
              exact StrictChain.cons (hc_last _ (by simp)) (StrictChain.cons hCU_st (StrictChain.singleton U))
            | cons h12 _ ih =>
              exact StrictChain.cons h12 (ih (fun A hA => hc A (List.mem_cons_of_mem _ hA))
                (fun A hA => hc_last A (List.mem_cons_of_mem _ hA)))
          have hc_inM : ∀ m ∈ c ++ [maxAvoid M a, U], m ∈ M := fun m hm => by
            rcases List.mem_append.mp hm with hm1 | hm2
            · exact (List.mem_filter.mp (hc m hm1)).1
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · exact hC_mem
              · simp at hm3; subst hm3; exact unionAll_mem hM_ne hM_uc
          have hbad := hM_H _ hc_inM hch'
          rw [List.length_append] at hbad
          simp only [List.length_cons, List.length_nil] at hbad
          omega
      have hG_ub := lem_h2_count hG_nd hG_ne hG_uc hG_H2
      let T0 := unionAll G
      have hT0_sub : subsetMask T0 (sdiffMask U ((1 <<< a) ||| (1 <<< b))) = true := by
        rw [unionAll_subset_iff]
        intro A hA
        have hA' := List.mem_filter.mp hA
        simp only [Bool.and_eq_true] at hA'
        have hAa : memBit a A = false := by simpa using hA'.2.1
        have hAb : memBit b A = false := by simpa using hA'.2.2
        rw [subsetMask_iff]; intro w hwA
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp (subset_unionAll hA'.1) w hwA, ?_⟩
        by_cases hwa : w = a
        · subst hwa; rw [hAa] at hwA; cases hwA
        · by_cases hwb : w = b
          · subst hwb; rw [hAb] at hwA; cases hwA
          · simp [hwa, hwb]
      let Uab := sdiffMask U ((1 <<< a) ||| (1 <<< b))
      have hcard_ab : maskCard Uab = n - 2 := by
        have hsub : subsetMask ((1 <<< a) ||| (1 <<< b)) U = true := by
          rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
          exact ⟨fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact haU,
                 fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hbU⟩
        have hc := maskCard_sdiff hsub
        have hdisj : ((1 <<< a) &&& (1 <<< b)) = 0 := by
          apply mask_ext.mp; intro w; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
          by_cases hwa : w = a
          · subst hwa; simp [hab]
          · simp [hwa]
        rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hc
        dsimp only [n, Uab] at hc ⊢
        omega
      have hT0_card_le : maskCard T0 ≤ maskCard Uab := maskCard_le_of_subset hT0_sub
      have hG_le : G.length ≤ maskCard T0 + 1 := hG_ub
      have hlen_eq : G.length = n - 1 := by omega
      have hT0_card_eq : maskCard T0 = maskCard Uab := by omega
      have hT0_eq : T0 = Uab := eq_of_subset_of_maskCard_eq hT0_sub hT0_card_eq
      have hG_ext := lem_h2_extremal_eq hG_nd hG_ne hG_uc hG_H2
        (by change G.length = maskCard T0 + 1; rw [hlen_eq, hT0_card_eq, hcard_ab]; omega)
      have hT0_eq' : unionAll G = Uab := hT0_eq
      rw [hT0_eq'] at hG_ext
      -- Bijection between G and Uab :: map (sdiffMask Uab (1<<<u))
      let Glist := Uab :: (maskElems Uab).map (fun u => sdiffMask Uab (1 <<< u))
      have hG_rev : ∀ A ∈ G, A ∈ Glist := fun A hA => by
        rcases hG_ext A hA with rfl | ⟨u, hu, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_maskElems.mpr hu, rfl⟩)
      have hGlist_len : Glist.length = G.length := by
        simp only [Glist, List.length_cons, List.length_map]
        have : (maskElems Uab).length = n - 2 := hcard_ab
        omega
      have hGlist_nd : Glist.Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hin; rw [List.mem_map] at hin; rcases hin with ⟨u, hu, heq⟩
          have hu' := mem_maskElems.mp hu
          have hbit := congrArg (memBit u) heq
          rw [memBit_sdiffMask, memBit_one_shiftLeft] at hbit
          simp [hu'] at hbit
        · apply nodup_map_of_injOn (maskElems_nodup Uab)
          intro u1 hu1 u2 hu2 heq
          have hu1' := mem_maskElems.mp hu1
          have hbit := congrArg (memBit u1) heq
          rw [memBit_sdiffMask, memBit_sdiffMask, memBit_one_shiftLeft] at hbit
          by_cases h12 : u1 = u2
          · exact h12
          · exfalso
            have h1 : memBit u1 (sdiffMask Uab (1 <<< u1)) = false := by
              rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp
            have h2 : memBit u1 (sdiffMask Uab (1 <<< u2)) = true := by
              rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp [hu1', beq_false_of_ne h12]
            rw [heq, h2] at h1; cases h1
      have hG_all := eq_of_nodup_subset_length_eq hG_nd hGlist_nd hG_rev hGlist_len.symm
      -- Upper 11 witnesses exhaust M_11
      let Wab := U :: (maskElems Uab).map (maxAvoid M)
      have hWab_sub : ∀ A ∈ Wab, A ∈ M.filter (fun A => memBit a A && memBit b A) := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hA'
        · exact List.mem_filter.mpr ⟨unionAll_mem hM_ne hM_uc, by simp [U, haU, hbU]⟩
        · rw [List.mem_map] at hA'; rcases hA' with ⟨u, hu, rfl⟩
          rw [mem_maskElems, memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hu
          have hu' := (Bool.and_eq_true _ _).mp hu
          have hua : u ≠ a := fun h => by subst h; simp at hu'
          have hub : u ≠ b := fun h => by subst h; simp at hu'
          exact List.mem_filter.mpr ⟨maxAvoid_mem hM_uc (by have := hle u; omega),
            by simp [crit_mem_maxAvoid hM hle hlen haU hu'.1 hfa hua.symm,
                     crit_mem_maxAvoid hM hle hlen hbU hu'.1 hfb hub.symm]⟩
      have hWab_nd : Wab.Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hin; rw [List.mem_map] at hin; rcases hin with ⟨u, hu, heq⟩
          rw [mem_maskElems, memBit_sdiffMask] at hu
          exact maxAvoid_ne_univ hM_uc ((Bool.and_eq_true _ _).mp hu).1 heq
        · apply nodup_map_of_injOn (maskElems_nodup Uab)
          intro u1 hu1 u2 hu2 heq
          rw [mem_maskElems, memBit_sdiffMask] at hu1 hu2
          exact Classical.byContradiction fun hne12 =>
            maxAvoid_ne_of_ne hM ((Bool.and_eq_true _ _).mp hu1).1 ((Bool.and_eq_true _ _).mp hu2).1 hne12 heq
      have hWab_len : Wab.length = n - 1 := by
        simp only [Wab, List.length_cons, List.length_map]
        have : (maskElems Uab).length = n - 2 := hcard_ab
        omega
      have hn11_eq : (M.filter (fun A => memBit a A && memBit b A)).length = n - 1 := by
        have h1 : (M.filter (fun A => !memBit a A && !memBit b A)).length =
            (M.filter (fun A => memBit a A && memBit b A)).length := hpar.1
        change G.length = (M.filter (fun A => memBit a A && memBit b A)).length at h1
        omega
      have hWab_rev := eq_of_nodup_subset_length_eq hWab_nd (hM_nd.filter _) hWab_sub (by omega)
      refine ⟨hlen_eq, hn11_eq, ?_, ?_, ?_⟩
      · intro u hu
        have hm := hG_all (sdiffMask Uab (1 <<< u)) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, mem_maskElems.mpr hu, rfl⟩))
        exact (List.mem_filter.mp hm).1
      · intro A hAM hAB
        rcases hG_ext A (List.mem_filter.mpr ⟨hAM, hAB⟩) with rfl | ⟨u, hu, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hu, rfl⟩
      · intro A hAM hAB
        have := hWab_rev A (List.mem_filter.mpr ⟨hAM, hAB⟩)
        rcases List.mem_cons.mp this with rfl | hA'
        · exact Or.inl rfl
        · rw [List.mem_map] at hA'; rcases hA' with ⟨u, hu, rfl⟩
          exact Or.inr ⟨u, mem_maskElems.mp hu, rfl⟩
    -- Generic count of M_{001} (avoid a, b, contain c) and M_{110} (contain a, b, avoid c)
    have hcount001 : ∀ a b c : Nat, memBit a U = true → memBit b U = true → memBit c U = true →
        freq M a = t → freq M b = t → freq M c = t → a ≠ b → a ≠ c → b ≠ c →
        (M.filter (fun A => (!memBit a A && !memBit b A) && memBit c A)).length = n - 2 := by
      intro a b c haU hbU hcU hfa hfb hfc hab hac hbc
      have p := hpair_exact a b haU hbU hfa hfb hab
      let Uab := sdiffMask U ((1 <<< a) ||| (1 <<< b))
      let S0 := sdiffMask Uab (1 <<< c)
      have hc_Uab : memBit c Uab = true := by
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        simp [hcU, hac.symm, hbc.symm]
      have hS0_mem : S0 ∈ M.filter (fun A => !memBit a A && !memBit b A) := by
        refine List.mem_filter.mpr ⟨p.2.2.1 c hc_Uab, ?_⟩
        have hsub : subsetMask S0 Uab = true := subsetMask_sdiff_left Uab (1 <<< c)
        have hS0_sub_Uab : !memBit a S0 && !memBit b S0 = true := by
          have haS : memBit a S0 = false := by
            cases ha : memBit a S0 with
            | false => rfl
            | true =>
              have := subsetMask_iff.mp hsub a ha
              rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at this
              simp at this
          have hbS : memBit b S0 = false := by
            cases hb : memBit b S0 with
            | false => rfl
            | true =>
              have := subsetMask_iff.mp hsub b hb
              rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at this
              simp at this
          simp [haS, hbS]
        exact hS0_sub_Uab
      have hS0_avc : !memBit c S0 = true := by
        have hcS0 : memBit c S0 = false := by rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp
        simp [hcS0]
      have huniq0 : ∀ A ∈ M.filter (fun A => !memBit a A && !memBit b A), !memBit c A = true → A = S0 := by
        intro A hA hnc
        have hA' := List.mem_filter.mp hA
        have hnc' : memBit c A = false := by simpa using hnc
        rcases p.2.2.2.1 A hA'.1 hA'.2 with rfl | ⟨u, hu, rfl⟩
        · rw [hc_Uab] at hnc'; cases hnc'
        · have hu_eq_c : u = c := Classical.byContradiction fun hne => by
            have hbit : memBit c (sdiffMask Uab (1 <<< u)) = true := by
              rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp [hc_Uab, Ne.symm hne]
            rw [hbit] at hnc'; cases hnc'
          subst hu_eq_c; rfl
      have h000 : ((M.filter (fun A => !memBit a A && !memBit b A)).filter (fun A => !memBit c A)).length = 1 :=
        singleton_filter_length (hM_nd.filter _) (fun A => !memBit c A) hS0_mem hS0_avc huniq0
      have hsp := length_filter_add_not (M.filter (fun A => !memBit a A && !memBit b A)) (fun A => memBit c A)
      rw [List.filter_filter, List.filter_filter] at hsp
      have h1 : M.filter (fun a_1 => memBit c a_1 && (!memBit a a_1 && !memBit b a_1)) =
          M.filter (fun A => (!memBit a A && !memBit b A) && memBit c A) :=
        List.filter_congr fun A _ => Bool.and_comm _ _
      have h0 : M.filter (fun a_1 => !memBit c a_1 && (!memBit a a_1 && !memBit b a_1)) =
          (M.filter (fun A => !memBit a A && !memBit b A)).filter (fun A => !memBit c A) := by
        rw [List.filter_filter]
      rw [h1, h0] at hsp
      omega
    have hcount110 : ∀ a b c : Nat, memBit a U = true → memBit b U = true → memBit c U = true →
        freq M a = t → freq M b = t → freq M c = t → a ≠ b → a ≠ c → b ≠ c →
        (M.filter (fun A => (memBit a A && memBit b A) && !memBit c A)).length = 1 := by
      intro a b c haU hbU hcU hfa hfb hfc hab hac hbc
      have p := hpair_exact a b haU hbU hfa hfb hab
      let Uab := sdiffMask U ((1 <<< a) ||| (1 <<< b))
      have hc_Uab : memBit c Uab = true := by
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
        simp [hcU, hac.symm, hbc.symm]
      have hCc_mem : maxAvoid M c ∈ M.filter (fun A => memBit a A && memBit b A) := by
        have haC := crit_mem_maxAvoid hM hle hlen haU hcU hfa hac
        have hbC := crit_mem_maxAvoid hM hle hlen hbU hcU hfb hbc
        exact List.mem_filter.mpr ⟨maxAvoid_mem hM_uc (by have := hle c; omega), by simp [haC, hbC]⟩
      have hCc_avc : !memBit c (maxAvoid M c) = true := by rw [maxAvoid_avoid M c]; rfl
      have huniq1 : ∀ A ∈ M.filter (fun A => memBit a A && memBit b A), !memBit c A = true → A = maxAvoid M c := by
        intro A hA hnc
        have hA' := List.mem_filter.mp hA
        have hnc' : memBit c A = false := by simpa using hnc
        rcases p.2.2.2.2 A hA'.1 hA'.2 with rfl | ⟨u, hu, rfl⟩
        · rw [hcU] at hnc'; cases hnc'
        · have hu_eq_c : u = c := Classical.byContradiction fun hne => by
            have huU : memBit u U = true := by
              rw [memBit_sdiffMask] at hu; exact (Bool.and_eq_true _ _).mp hu |>.1
            have hcCu := crit_mem_maxAvoid hM hle hlen hcU huU hfc (Ne.symm hne)
            rw [hcCu] at hnc'; cases hnc'
          subst hu_eq_c; rfl
      have hres := singleton_filter_length (hM_nd.filter _) (fun A => !memBit c A) hCc_mem hCc_avc huniq1
      rw [List.filter_filter] at hres
      have hcongr : M.filter (fun A => (memBit a A && memBit b A) && !memBit c A) =
          M.filter (fun A => !memBit c A && (memBit a A && memBit b A)) :=
        List.filter_congr fun A _ => Bool.and_comm _ _
      rw [hcongr]
      exact hres
    -- Now sum f(x) over the 4 (y,z)-cells!
    have hm100 : (M.filter (fun A => (!memBit y A && !memBit z A) && memBit x A)).length = n - 2 :=
      hcount001 y z x hyU hzU hxU hfy hfz hfx hyz hxy.symm hxz.symm
    have hm101 : (M.filter (fun A => (memBit x A && memBit z A) && !memBit y A)).length = 1 :=
      hcount110 x z y hxU hzU hyU hfx hfz hfy hxz hxy hyz.symm
    have hm110 : (M.filter (fun A => (memBit x A && memBit y A) && !memBit z A)).length = 1 :=
      hcount110 x y z hxU hyU hzU hfx hfy hfz hxy hxz hyz
    have hm111 : (M.filter (fun A => (memBit x A && memBit y A) && memBit z A)).length = n - 2 := by
      have p := hpair_exact x y hxU hyU hfx hfy hxy
      have hsp := length_filter_add_not (M.filter (fun A => memBit x A && memBit y A)) (fun A => memBit z A)
      rw [List.filter_filter, List.filter_filter] at hsp
      have h1 : M.filter (fun a => memBit z a && (memBit x a && memBit y a)) =
          M.filter (fun A => (memBit x A && memBit y A) && memBit z A) :=
        List.filter_congr fun A _ => Bool.and_comm _ _
      have h0 : M.filter (fun a => !memBit z a && (memBit x a && memBit y a)) =
          M.filter (fun A => (memBit x A && memBit y A) && !memBit z A) :=
        List.filter_congr fun A _ => Bool.and_comm _ _
      rw [h1, h0, hm110, p.2.1] at hsp
      omega
    -- Split freq M x by y, then by z
    have hsp_y := length_filter_add_not (M.filter (fun A => memBit x A)) (fun A => memBit y A)
    have hsp_y1 := length_filter_add_not (M.filter (fun A => memBit x A && memBit y A)) (fun A => memBit z A)
    have hsp_y0 := length_filter_add_not (M.filter (fun A => memBit x A && !memBit y A)) (fun A => memBit z A)
    rw [List.filter_filter, List.filter_filter] at hsp_y hsp_y1 hsp_y0
    have hcongr11_a : M.filter (fun A => memBit y A && memBit x A) = M.filter (fun A => memBit x A && memBit y A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    have hcongr10_a : M.filter (fun A => !memBit y A && memBit x A) = M.filter (fun A => memBit x A && !memBit y A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    have hcongr111 : M.filter (fun a => memBit z a && (memBit x a && memBit y a)) =
        M.filter (fun A => (memBit x A && memBit y A) && memBit z A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    have hcongr110 : M.filter (fun a => !memBit z a && (memBit x a && memBit y a)) =
        M.filter (fun A => (memBit x A && memBit y A) && !memBit z A) :=
      List.filter_congr fun A _ => Bool.and_comm _ _
    have hcongr101 : M.filter (fun a => memBit z a && (memBit x a && !memBit y a)) =
        M.filter (fun A => (memBit x A && memBit z A) && !memBit y A) := by
      apply List.filter_congr; intro A _; cases memBit x A <;> cases memBit y A <;> cases memBit z A <;> rfl
    have hcongr100 : M.filter (fun a => !memBit z a && (memBit x a && !memBit y a)) =
        M.filter (fun A => (!memBit y A && !memBit z A) && memBit x A) := by
      apply List.filter_congr; intro A _; cases memBit x A <;> cases memBit y A <;> cases memBit z A <;> rfl
    rw [hcongr11_a, hcongr10_a] at hsp_y
    rw [hcongr111, hcongr110] at hsp_y1
    rw [hcongr101, hcongr100] at hsp_y0
    have hfx' : (M.filter (fun A => memBit x A)).length = t := hfx
    have ht_lb' : t ≥ 2 * n - 1 := ht_lb
    omega

/-! ## Exact Height-5, `n >= 5`, `t >= 9`, JI Decomposition, `rho_c >= 3` -/

theorem lem_min5_exact_height5 {F : Family} (hF : MinimalCounterexample 5 F) :
    ¬ HeightAtMost F 4 := by
  intro hh4
  exact hF.1.2.2 (thm_tian_height4 F hF.1.1.1 hF.1.1.2.1 hF.1.1.2.2.1 hF.1.1.2.2.2 hh4)

theorem lem_min5_n_ge_5 {F : Family} (hF : MinimalCounterexample 5 F) :
    maskCard (unionAll F) ≥ 5 := by
  exact Classical.byContradiction fun hlt => by
    have hU4 : maskCard (unionAll F) ≤ 4 := by omega
    have hge2 : ∀ a ∈ F, 2 ≤ maskCard a := fun a ha => no_singletons hF.1 a ha
    have hH3 : HeightAtMost F 3 := height_le_of_min_card_ge2 hge2 (fun a ha => subset_unionAll ha) hU4
    have hH4 : HeightAtMost F 4 := fun c hc hch => Nat.le_trans (hH3 c hc hch) (by omega)
    exact lem_min5_exact_height5 hF hH4

theorem lem_min5_t_ge_9 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) : t ≥ 9 := by
  have hn5 := lem_min5_n_ge_5 hF
  have htlb := prop_t_ge_2n_sub_1 hF t hlen
  omega

def isJI (F : Family) (B : Nat) : Bool :=
  (F.any (· == B)) && F.all (fun a => F.all (fun b => ((a ||| b) != B) || (a == B) || (b == B)))

theorem isJI_iff (F : Family) (B : Nat) :
    isJI F B = true ↔ JoinIrreducible F B := by
  unfold isJI JoinIrreducible
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨hx, fun a ha b hb hab => by
      have hh := h a ha b hb
      rcases hh with (hne | rfl) | rfl
      · exact False.elim (hne hab)
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
  · rintro ⟨hmem, h⟩
    refine ⟨⟨B, hmem, rfl⟩, fun a ha b hb => ?_⟩
    by_cases hab : (a ||| b) = B
    · rcases h a ha b hb hab with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    · exact Or.inl (Or.inl hab)

theorem lem_ji_decomp {F : Family} :
    ∀ k : Nat, ∀ A ∈ F, maskCard A ≤ k →
      A = unionAll (F.filter (fun J => isJI F J && subsetMask J A)) := by
  intro k
  induction k with
  | zero =>
    intro A hA hk0
    let S := unionAll (F.filter (fun J => isJI F J && subsetMask J A))
    by_cases hA0 : A = 0
    · subst hA0
      have hsub : subsetMask S 0 = true := by
        rw [unionAll_subset_iff]
        intro J hJ
        exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).2
      exact (subsetMask_antisymm hsub (subsetMask_iff.mpr fun _ hf => by rw [memBit_zero] at hf; cases hf)).symm
    · exfalso; have := maskCard_pos_iff.mpr hA0; omega
  | succ k ih =>
    intro A hA hk
    let sub := F.filter (fun J => isJI F J && subsetMask J A)
    let S := unionAll sub
    have hSA : subsetMask S A = true := by
      rw [unionAll_subset_iff]
      intro J hJ
      exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).2
    have hAS : subsetMask A S = true := by
      by_cases hji : JoinIrreducible F A
      · apply subset_unionAll
        exact List.mem_filter.mpr ⟨hA, by simp [(isJI_iff F A).mpr hji, subsetMask_refl A]⟩
      · have hnot : ¬ (∀ a ∈ F, ∀ b ∈ F, (a ||| b) = A → a = A ∨ b = A) := fun hall => hji ⟨hA, hall⟩
        have hex : ∃ a ∈ F, ∃ b ∈ F, (a ||| b) = A ∧ a ≠ A ∧ b ≠ A :=
          Classical.byContradiction fun hnone => hnot fun a ha b hb hab =>
            Classical.byContradiction fun hne => hnone ⟨a, ha, b, hb, hab, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
        rcases hex with ⟨a, ha, b, hb, hab, hane, hbne⟩
        have haA_sub : subsetMask a A = true := hab ▸ subsetMask_or_left a b
        have hbA_sub : subsetMask b A = true := hab ▸ subsetMask_or_right a b
        have ha_lt : maskCard a ≤ k := by
          have := maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hane, haA_sub⟩)
          omega
        have hb_lt : maskCard b ≤ k := by
          have := maskCard_lt_of_strictSubset (strictSubsetMask_iff.mpr ⟨hbne, hbA_sub⟩)
          omega
        have ha_eq := ih a ha ha_lt
        have hb_eq := ih b hb hb_lt
        have haS : subsetMask a S = true := by
          rw [ha_eq, unionAll_subset_iff]
          intro J hJ
          have hJ' := List.mem_filter.mp hJ
          have hJp := (Bool.and_eq_true _ _).mp hJ'.2
          apply subset_unionAll
          exact List.mem_filter.mpr ⟨hJ'.1, by simp [hJp.1, subsetMask_trans hJp.2 haA_sub]⟩
        have hbS : subsetMask b S = true := by
          rw [hb_eq, unionAll_subset_iff]
          intro J hJ
          have hJ' := List.mem_filter.mp hJ
          have hJp := (Bool.and_eq_true _ _).mp hJ'.2
          apply subset_unionAll
          exact List.mem_filter.mpr ⟨hJ'.1, by simp [hJp.1, subsetMask_trans hJp.2 hbA_sub]⟩
        rw [← hab, or_subsetMask_iff]
        exact ⟨haS, hbS⟩
    exact subsetMask_antisymm hAS hSA

theorem lem_rho_c_ge_3 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t) :
    (∀ J, JoinIrreducible F J → ¬ subsetMask (critMask F t) J = true) ∧
    (∀ J1 J2, JoinIrreducible F J1 → JoinIrreducible F J2 →
      ¬ ∀ x, memBit x (critMask F t) = true → memBit x J1 = true ∨ memBit x J2 = true) := by
  have hnd := hF.1.1.1
  have hno := hF.1.1.2.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  have ht9 := lem_min5_t_ge_9 hF hlen
  refine ⟨?_, ?_⟩
  · intro J hji hsub
    have hpr := erase_ji_preserves F J hnd huc hno hH hji
    have hne1 : F.erase J ≠ [] := by intro hem; rw [hem, List.length_nil] at hpr; omega
    have hmaj1 : HasStrictMajority (F.erase J) := Classical.byContradiction fun hnot => by
      have hce1 : IsCounterexample 5 (F.erase J) :=
        ⟨⟨hpr.1, hne1, hpr.2.2.1, hpr.2.1⟩, hpr.2.2.2.1, hnot⟩
      have := hF.2.1 _ hce1
      omega
    exact lemma_rho_c_ge_3_one F (critMask F t) t J hnd huc hno hH hlen hji
      (fun x hx => (memBit_critMask_iff F t x).mp hx |>.2)
      (fun x hx => Classical.byContradiction fun hge => by
        have hfx := hle x
        have hxU : memBit x (unionAll F) = true := by
          have hxpos : freq F x > 0 := by omega
          have hfm : F.filter (fun A => memBit x A) ≠ [] := by
            intro hem; unfold freq at hxpos; rw [hem, List.length_nil] at hxpos; omega
          obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil _ hfm
          have hA' := List.mem_filter.mp hA
          exact subsetMask_iff.mp (subset_unionAll hA'.1) x hA'.2
        have hK := (memBit_critMask_iff F t x).mpr ⟨hxU, by omega⟩
        rw [hK] at hx; cases hx)
      hsub hmaj1
  · intro J1 J2 hji1 hji2 hcov
    by_cases heq12 : J1 = J2
    · subst heq12
      have hsub : subsetMask (critMask F t) J1 = true := subsetMask_iff.mpr fun x hx => by
        rcases hcov x hx with h | h <;> exact h
      have hpr := erase_ji_preserves F J1 hnd huc hno hH hji1
      have hne1 : F.erase J1 ≠ [] := by intro hem; rw [hem, List.length_nil] at hpr; omega
      have hmaj1 : HasStrictMajority (F.erase J1) := Classical.byContradiction fun hnot => by
        have := hF.2.1 _ ⟨⟨hpr.1, hne1, hpr.2.2.1, hpr.2.1⟩, hpr.2.2.2.1, hnot⟩
        omega
      exact lemma_rho_c_ge_3_one F (critMask F t) t J1 hnd huc hno hH hlen hji1
        (fun x hx => (memBit_critMask_iff F t x).mp hx |>.2)
        (fun x hx => Classical.byContradiction fun hge => by
          have hfx := hle x
          have hxU : memBit x (unionAll F) = true := by
            have hxpos : freq F x > 0 := by omega
            have hfm : F.filter (fun A => memBit x A) ≠ [] := by
              intro hem; unfold freq at hxpos; rw [hem, List.length_nil] at hxpos; omega
            obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil _ hfm
            have hA' := List.mem_filter.mp hA
            exact subsetMask_iff.mp (subset_unionAll hA'.1) x hA'.2
          have hK := (memBit_critMask_iff F t x).mpr ⟨hxU, by omega⟩
          rw [hK] at hx; cases hx)
        hsub hmaj1
    · have hpr1 := erase_ji_preserves F J1 hnd huc hno hH hji1
      have hj2_mem1 : J2 ∈ F.erase J1 := (mem_erase_iff_of_nodup hnd).mpr ⟨fun h => heq12 h.symm, hji2.1⟩
      have hj2_ji1 : JoinIrreducible (F.erase J1) J2 := by
        refine ⟨hj2_mem1, ?_⟩
        intro a ha b hb hab
        exact hji2.2 a ((mem_erase_iff_of_nodup hnd).mp ha).2 b ((mem_erase_iff_of_nodup hnd).mp hb).2 hab
      have hpr2 := erase_ji_preserves (F.erase J1) J2 hpr1.1 hpr1.2.1 hpr1.2.2.1 hpr1.2.2.2.1 hj2_ji1
      have hne2 : (F.erase J1).erase J2 ≠ [] := by
        intro hem; rw [hem, List.length_nil] at hpr2; omega
      have hmaj2 : HasStrictMajority ((F.erase J1).erase J2) := Classical.byContradiction fun hnot => by
        have hce2 : IsCounterexample 5 ((F.erase J1).erase J2) :=
          ⟨⟨hpr2.1, hne2, hpr2.2.2.1, hpr2.2.1⟩, hpr2.2.2.2.1, hnot⟩
        have := hF.2.1 _ hce2
        omega
      obtain ⟨x, hx⟩ := hmaj2
      have hfr1 := freq_erase_add F J1 x hji1.1
      have hfr2 := freq_erase_add (F.erase J1) J2 x hj2_mem1
      by_cases hxK : memBit x (critMask F t) = true
      · have hfx := (memBit_critMask_iff F t x).mp hxK |>.2
        rcases hcov x hxK with h1 | h2
        · rw [h1] at hfr1; simp only [↓reduceIte] at hfr1
          cases hb2 : memBit x J2 <;> simp [hb2] at hfr2 <;> omega
        · rw [h2] at hfr2; simp only [↓reduceIte] at hfr2
          cases hb1 : memBit x J1 <;> simp [hb1] at hfr1 <;> omega
      · have hfx : freq F x < t := Classical.byContradiction fun hge => by
          have hfx_le := hle x
          have hxpos : freq F x > 0 := by omega
          have hfm : F.filter (fun A => memBit x A) ≠ [] := by
            intro hem; unfold freq at hxpos; rw [hem, List.length_nil] at hxpos; omega
          obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil _ hfm
          have hA' := List.mem_filter.mp hA
          have hxU := subsetMask_iff.mp (subset_unionAll hA'.1) x hA'.2
          have hK := (memBit_critMask_iff F t x).mpr ⟨hxU, by omega⟩
          exact hxK hK
        cases hb1 : memBit x J1 <;> cases hb2 : memBit x J2 <;> simp [hb1, hb2] at hfr1 hfr2 <;> omega

/-! ## Critical Coatoms, Pair Dichotomy, and Three-Trace Normal Form (Tian T3, T4) -/

def avoidPair (F : Family) (x y : Nat) : Family :=
  F.filter (fun A => !memBit x A && !memBit y A)

def topAvoidPair (F : Family) (x y : Nat) : Nat :=
  unionAll (avoidPair F x y)

theorem avoidPair_unionClosed {F : Family} (huc : UnionClosed F) (x y : Nat) :
    UnionClosed (avoidPair F x y) := by
  intro a ha b hb
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  simp only [Bool.and_eq_true] at ha' hb'
  have hax : memBit x a = false := by simpa using ha'.2.1
  have hay : memBit y a = false := by simpa using ha'.2.2
  have hbx : memBit x b = false := by simpa using hb'.2.1
  have hby : memBit y b = false := by simpa using hb'.2.2
  exact List.mem_filter.mpr ⟨huc a ha'.1 b hb'.1, by simp [memBit_or, hax, hay, hbx, hby]⟩

theorem topAvoidPair_mem {h : Nat} {F : Family} (hF : MinimalCounterexample h F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxU : memBit x (unionAll F) = true) (hyU : memBit y (unionAll F) = true)
    (hfx : freq F x = t) (hfy : freq F y = t) (hne : x ≠ y) :
    topAvoidPair F x y ∈ avoidPair F x y ∧
    (avoidPair F x y).length ≥ maskCard (unionAll F) - 1 := by
  have hpar := lem_pair_parity hF hlen hle hxU hyU hfx hfy hne
  have hge : (avoidPair F x y).length ≥ maskCard (unionAll F) - 1 := by
    unfold avoidPair; omega
  have hneG : avoidPair F x y ≠ [] := by
    have hn3 : maskCard (unionAll F) ≥ 2 := by
      have hnd2 : ([x, y] : List Nat).Nodup := by simp [hne]
      exact nodup_length_le_of_subset hnd2 fun w hw => by
        rw [mem_maskElems]; rcases List.mem_cons.mp hw with rfl | hw'
        · exact hxU
        · simp at hw'; subst hw'; exact hyU
    intro hem; rw [hem, List.length_nil] at hge; omega
  exact ⟨unionAll_mem hneG (avoidPair_unionClosed hF.1.1.2.2.2 x y), hge⟩

theorem exists_three_chain_to_top {G : Family} (hne : G ≠ []) (huc : UnionClosed G)
    (hnot : ¬ HeightAtMost G 2) :
    ∃ A ∈ G, ∃ B ∈ G, strictSubsetMask A B = true ∧ strictSubsetMask B (unionAll G) = true := by
  have hex : ∃ c, (∀ a ∈ c, a ∈ G) ∧ StrictChain c ∧ c.length > 2 :=
    Classical.byContradiction fun hn => hnot fun c hc hch =>
      Classical.byContradiction fun hgt => hn ⟨c, hc, hch, by omega⟩
  rcases hex with ⟨c, hcG, hch, hlen⟩
  cases hch with
  | nil => simp at hlen
  | singleton => simp at hlen
  | @cons a b rest hab hrest =>
    cases hrest with
    | singleton => simp at hlen
    | @cons b' c' rest' hbc _ =>
      have hT : unionAll G ∈ G := unionAll_mem hne huc
      have hcT : subsetMask c' (unionAll G) = true := subset_unionAll (hcG c' (by simp))
      exact ⟨a, hcG a (by simp), b, hcG b (by simp), hab, strictSubset_subset_strict hbc hcT⟩

theorem topAvoidPair_subset_sdiff {F : Family} {x y : Nat} :
    subsetMask (topAvoidPair F x y) (sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))) = true := by
  rw [topAvoidPair, unionAll_subset_iff]; intro A hA
  have hA' := List.mem_filter.mp hA
  simp only [Bool.and_eq_true] at hA'
  have hAx : memBit x A = false := by simpa using hA'.2.1
  have hAy : memBit y A = false := by simpa using hA'.2.2
  rw [subsetMask_iff]; intro w hw
  rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
  refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp (subset_unionAll hA'.1) w hw, ?_⟩
  by_cases hwx : w = x
  · subst hwx; rw [hAx] at hw; cases hw
  · by_cases hwy : w = y
    · subst hwy; rw [hAy] at hw; cases hw
    · simp [hwx, hwy]

theorem topAvoidPair_eq_of_h2 {F : Family} (hnd : F.Nodup) (huc : UnionClosed F)
    {x y : Nat} (hxU : memBit x (unionAll F) = true) (hyU : memBit y (unionAll F) = true)
    (hne : x ≠ y) (hge : (avoidPair F x y).length ≥ maskCard (unionAll F) - 1)
    (hT_mem : topAvoidPair F x y ∈ avoidPair F x y)
    (hH2 : HeightAtMost (avoidPair F x y) 2) :
    topAvoidPair F x y = sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)) := by
  have hG_ne : avoidPair F x y ≠ [] := fun hem => by rw [hem] at hT_mem; cases hT_mem
  have hG_ub := lem_h2_count (hnd.filter _) hG_ne (avoidPair_unionClosed huc x y) hH2
  have hT_sub := @topAvoidPair_subset_sdiff F x y
  have hcard_xy : maskCard (sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))) = maskCard (unionAll F) - 2 := by
    have hsub : subsetMask ((1 <<< x) ||| (1 <<< y)) (unionAll F) = true := by
      rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
      exact ⟨fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hxU,
             fun w hw => by rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw; exact hyU⟩
    have hc := maskCard_sdiff hsub
    have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
      apply mask_ext.mp; intro w; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
      by_cases hwx : w = x
      · subst hwx; simp [hne]
      · simp [hwx]
    rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hc
    omega
  have hT_le := maskCard_le_of_subset hT_sub
  exact eq_of_subset_of_maskCard_eq hT_sub (by change (avoidPair F x y).length ≤ maskCard (topAvoidPair F x y) + 1 at hG_ub; omega)

theorem thm_critical_coatom {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x : Nat} (hxK : memBit x (critMask F t) = true) :
    maxAvoid F x = sdiffMask (unionAll F) (1 <<< x) := by
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have hK3 := (lem_even_and_critical_three hF).choose_spec
  -- Extract y in K with y != x directly from maskElems K
  have hK_ge3 : maskCard (critMask F t) ≥ 3 := by
    obtain ⟨t0, _, hlen0, _, hK⟩ := lem_even_and_critical_three hF
    have : t0 = t := by omega
    subst this; exact hK
  have hex_y : ∃ y, memBit y (critMask F t) = true ∧ y ≠ x := by
    exact Classical.byContradiction fun hnone => by
      have hle1 : maskCard (critMask F t) ≤ 1 := by
        have hsub : ∀ w ∈ maskElems (critMask F t), w ∈ [x] := fun w hw => by
          rw [mem_maskElems] at hw
          exact Classical.byContradiction fun hne => hnone ⟨w, hw, by simpa using hne⟩
        have := nodup_length_le_of_subset (maskElems_nodup (critMask F t)) hsub
        unfold maskCard; simp at this ⊢; exact this
      omega
  rcases hex_y with ⟨y, hyK, hyx⟩
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  let U := unionAll F
  let G := avoidPair F x y
  let Txy := topAvoidPair F x y
  have hnd := hF.1.1.1
  have hne := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  obtain ⟨hTxy_mem, hG_ge⟩ := topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hyx.symm
  have hG_nd : G.Nodup := hnd.filter _
  have hG_uc : UnionClosed G := avoidPair_unionClosed huc x y
  have hCx_mem := maxAvoid_mem huc (show freq F x < F.length by omega)
  have hCx_U : subsetMask (maxAvoid F x) U = true := subset_unionAll hCx_mem
  have hCx_avoid : memBit x (maxAvoid F x) = false := maxAvoid_avoid F x
  have hCx_sub_Ux : subsetMask (maxAvoid F x) (sdiffMask U (1 <<< x)) = true := by
    rw [subsetMask_iff]; intro w hw
    rw [memBit_sdiffMask, memBit_one_shiftLeft]
    refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp hCx_U w hw, ?_⟩
    by_cases hwx : w = x
    · subst hwx; rw [hCx_avoid] at hw; cases hw
    · simp [hwx]
  by_cases hH2 : HeightAtMost G 2
  · have hTxy_eq : Txy = sdiffMask U ((1 <<< x) ||| (1 <<< y)) :=
      topAvoidPair_eq_of_h2 hnd huc hxU hyU hyx.symm hG_ge hTxy_mem hH2
    have hTxy_sub_Cx : subsetMask Txy (maxAvoid F x) = true := by
      have hTxy_F := List.mem_filter.mp hTxy_mem
      have hTx : memBit x Txy = false := by simpa using (Bool.and_eq_true _ _).mp hTxy_F.2 |>.1
      exact subset_maxAvoid hTxy_F.1 hTx
    have hyCx := crit_mem_maxAvoid hF hle hlen hyU hxU hfy hyx
    have hUx_sub_Cx : subsetMask (sdiffMask U (1 <<< x)) (maxAvoid F x) = true := by
      rw [subsetMask_iff]; intro w hw
      rw [memBit_sdiffMask, memBit_one_shiftLeft] at hw
      have hw' := (Bool.and_eq_true _ _).mp hw
      have hne_x : w ≠ x := fun h => by subst h; simp at hw'
      by_cases hwy : w = y
      · subst hwy; exact hyCx
      · have hw_xy : memBit w Txy = true := by
          rw [hTxy_eq, memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
          simp [hw'.1, hne_x, hwy]
        exact subsetMask_iff.mp hTxy_sub_Cx w hw_xy
    exact subsetMask_antisymm hCx_sub_Ux hUx_sub_Cx
  · have hG_ne : G ≠ [] := fun hem => by dsimp only [G] at hem; rw [hem] at hTxy_mem; cases hTxy_mem
    obtain ⟨A, hA, B, hB, hAB, hBT⟩ := exists_three_chain_to_top hG_ne hG_uc hH2
    have hAF := (List.mem_filter.mp hA).1
    have hBF := (List.mem_filter.mp hB).1
    have hTF := (List.mem_filter.mp hTxy_mem).1
    have hT_av_x : memBit x Txy = false := by
      simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hTxy_mem).2 |>.1
    have hTC : strictSubsetMask Txy (maxAvoid F x) = true := by
      refine strictSubsetMask_iff.mpr ⟨?_, subset_maxAvoid hTF hT_av_x⟩
      intro heq
      have hyC := crit_mem_maxAvoid hF hle hlen hyU hxU hfy hyx
      have hTy : memBit y Txy = false := by
        simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hTxy_mem).2 |>.2
      dsimp only [Txy] at heq; rw [← heq, hTy] at hyC; cases hyC
    have hCxU_union : ∀ X ∈ F, memBit x X = true → (maxAvoid F x ||| X) = U := by
      intro X hX hxX
      exact Classical.byContradiction fun hneU => by
        have hCX_mem : (maxAvoid F x ||| X) ∈ F := huc _ hCx_mem X hX
        have hCX_U : strictSubsetMask (maxAvoid F x ||| X) U = true :=
          strictSubsetMask_iff.mpr ⟨hneU, subset_unionAll hCX_mem⟩
        have hC_CX : strictSubsetMask (maxAvoid F x) (maxAvoid F x ||| X) = true := by
          refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_or_left _ _⟩
          intro heq
          have hbit := congrArg (memBit x) heq
          rw [memBit_or, hCx_avoid, hxX] at hbit
          cases hbit
        have hch6 : StrictChain [A, B, Txy, maxAvoid F x, maxAvoid F x ||| X, U] :=
          StrictChain.cons hAB (StrictChain.cons hBT (StrictChain.cons hTC
            (StrictChain.cons hC_CX (StrictChain.cons hCX_U (StrictChain.singleton U)))))
        have hc6 : ∀ m ∈ [A, B, Txy, maxAvoid F x, maxAvoid F x ||| X, U], m ∈ F := fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm; · exact hAF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hBF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hTF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hCx_mem
          rcases List.mem_cons.mp hm with rfl | hm; · exact hCX_mem
          simp at hm; subst hm; exact unionAll_mem hne huc
        have hbad := hH _ hc6 hch6
        simp at hbad
    have hUx_sub_Cx : subsetMask (sdiffMask U (1 <<< x)) (maxAvoid F x) = true := by
      rw [subsetMask_iff]; intro q hq
      rw [memBit_sdiffMask, memBit_one_shiftLeft] at hq
      have hq' := (Bool.and_eq_true _ _).mp hq
      have hqx : q ≠ x := fun h => by subst h; simp at hq'
      exact Classical.byContradiction fun hqC => by
        simp only [Bool.not_eq_true] at hqC
        obtain ⟨X, hX, hdiff⟩ := lem_separating hF hxU hq'.1 hqx.symm
        cases hxX : memBit x X with
        | false =>
          have hsub_C := subset_maxAvoid hX hxX
          cases hqX : memBit q X with
          | false => exact hdiff (hxX.trans hqX.symm)
          | true => rw [memBit_of_subsetMask hsub_C hqX] at hqC; cases hqC
        | true =>
          have hu := hCxU_union X hX hxX
          have hbit := congrArg (memBit q) hu
          rw [memBit_or, hqC, hq'.1] at hbit
          cases hqX : memBit q X with
          | true => exact hdiff (hxX.trans hqX.symm)
          | false => rw [hqX] at hbit; cases hbit
    exact subsetMask_antisymm hCx_sub_Ux hUx_sub_Cx

theorem thm_pair_dichotomy {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y) :
    topAvoidPair F x y = sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y)) ∨
    (2 * (avoidPair F x y).length ≥ t + 1 ∧ (avoidPair F x y).length ≥ maskCard (unionAll F)) := by
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  let U := unionAll F
  let G := avoidPair F x y
  let T := topAvoidPair F x y
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  have hpar := lem_pair_parity hF hlen hle hxU hyU hfx hfy hne
  obtain ⟨hT_mem, hG_ge⟩ := topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne
  have hG_nd : G.Nodup := hnd.filter _
  have hG_ne : G ≠ [] := fun hem => by dsimp only [G] at hem; rw [hem] at hT_mem; cases hT_mem
  have hG_uc : UnionClosed G := avoidPair_unionClosed huc x y
  by_cases hT_full : T = sdiffMask U ((1 <<< x) ||| (1 <<< y))
  · exact Or.inl hT_full
  · refine Or.inr ?_
    have hnotH2 : ¬ HeightAtMost G 2 := fun hH2 =>
      hT_full (topAvoidPair_eq_of_h2 hnd huc hxU hyU hne hG_ge hT_mem hH2)
    obtain ⟨A, hA, B, hB, hAB, hBT⟩ := exists_three_chain_to_top hG_ne hG_uc hnotH2
    have hAF := (List.mem_filter.mp hA).1
    have hBF := (List.mem_filter.mp hB).1
    have hTF := (List.mem_filter.mp hT_mem).1
    have hCx := thm_critical_coatom hF hlen hle hxK
    have hCy := thm_critical_coatom hF hlen hle hyK
    have hT_sub_U : subsetMask T (sdiffMask U ((1 <<< x) ||| (1 <<< y))) = true :=
      @topAvoidPair_subset_sdiff F x y
    have hq_exists : ∃ q : Nat, memBit q (sdiffMask (sdiffMask U ((1 <<< x) ||| (1 <<< y))) T) = true := by
      exact Classical.byContradiction fun hnone => hT_full (subsetMask_antisymm hT_sub_U (by
        rw [subsetMask_iff]; intro w hw
        exact Classical.byContradiction fun hwT => by
          simp only [Bool.not_eq_true] at hwT
          exact hnone ⟨w, by rw [memBit_sdiffMask, hw, hwT]; rfl⟩))
    rcases hq_exists with ⟨q, hq⟩
    rw [memBit_sdiffMask, memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hq
    have hq' := (Bool.and_eq_true _ _).mp hq
    have hqU : memBit q U = true := (Bool.and_eq_true _ _).mp hq'.1 |>.1
    have hqx : q ≠ x := by intro h; subst h; simp at hq'
    have hqy : q ≠ y := by intro h; subst h; simp at hq'
    have hqT : memBit q T = false := by simpa using hq'.2
    have h10_sub_q : ∀ X ∈ F.filter (fun A => memBit x A && !memBit y A), X ∈ F.filter (fun A => memBit q A) := by
      intro X hX
      have hX' := List.mem_filter.mp hX
      simp only [Bool.and_eq_true] at hX'
      have hXx : memBit x X = true := hX'.2.1
      have hXy : memBit y X = false := by simpa using hX'.2.2
      have hTX_sub_Cy : subsetMask (T ||| X) (sdiffMask U (1 <<< y)) = true := by
        rw [or_subsetMask_iff]
        refine ⟨?_, ?_⟩
        · rw [subsetMask_iff]; intro w hw
          have := subsetMask_iff.mp hT_sub_U w hw
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at this
          have := (Bool.and_eq_true _ _).mp this
          rw [memBit_sdiffMask, memBit_one_shiftLeft]; refine Bool.and_eq_true _ _ |>.mpr ⟨this.1, ?_⟩
          by_cases hwy : w = y <;> simp [hwy] at this ⊢
        · rw [subsetMask_iff]; intro w hw
          rw [memBit_sdiffMask, memBit_one_shiftLeft]
          refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp (subset_unionAll hX'.1) w hw, ?_⟩
          by_cases hwy : w = y
          · subst hwy; rw [hXy] at hw; cases hw
          · simp [hwy]
      have hT_TX : strictSubsetMask T (T ||| X) = true := by
        refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_or_left _ _⟩
        intro heq
        have hTx : memBit x T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hT_mem).2 |>.1
        have hbit := congrArg (memBit x) heq
        rw [memBit_or, hTx, hXx] at hbit; cases hbit
      have hTX_eq_Cy : (T ||| X) = sdiffMask U (1 <<< y) := Classical.byContradiction fun hne_Cy => by
        have hCy_mem : maxAvoid F y ∈ F := maxAvoid_mem huc (by have := hle y; omega)
        rw [hCy] at hCy_mem
        have hCy_U : strictSubsetMask (sdiffMask U (1 <<< y)) U = true :=
          strictSubsetMask_iff.mpr ⟨by rw [← hCy]; exact maxAvoid_ne_univ huc hyU, subsetMask_sdiff_left U (1 <<< y)⟩
        have hch6 : StrictChain [A, B, T, T ||| X, sdiffMask U (1 <<< y), U] :=
          StrictChain.cons hAB (StrictChain.cons hBT (StrictChain.cons hT_TX
            (StrictChain.cons (strictSubsetMask_iff.mpr ⟨hne_Cy, hTX_sub_Cy⟩)
              (StrictChain.cons hCy_U (StrictChain.singleton U)))))
        have hc6 : ∀ m ∈ [A, B, T, T ||| X, sdiffMask U (1 <<< y), U], m ∈ F := fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm; · exact hAF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hBF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hTF
          rcases List.mem_cons.mp hm with rfl | hm; · exact huc _ hTF X hX'.1
          rcases List.mem_cons.mp hm with rfl | hm; · exact hCy_mem
          simp at hm; subst hm; exact unionAll_mem hneF huc
        have hbad := hH _ hc6 hch6; simp at hbad
      have hqCy : memBit q (sdiffMask U (1 <<< y)) = true := by
        rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp [hqU, hqy]
      rw [← hTX_eq_Cy, memBit_or, hqT, Bool.false_or] at hqCy
      exact List.mem_filter.mpr ⟨hX'.1, hqCy⟩
    have h01_sub_q : ∀ X ∈ F.filter (fun A => !memBit x A && memBit y A), X ∈ F.filter (fun A => memBit q A) := by
      intro X hX
      have hX' := List.mem_filter.mp hX
      simp only [Bool.and_eq_true] at hX'
      have hXx : memBit x X = false := by simpa using hX'.2.1
      have hXy : memBit y X = true := hX'.2.2
      have hTX_sub_Cx : subsetMask (T ||| X) (sdiffMask U (1 <<< x)) = true := by
        rw [or_subsetMask_iff]
        refine ⟨?_, ?_⟩
        · rw [subsetMask_iff]; intro w hw
          have := subsetMask_iff.mp hT_sub_U w hw
          rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at this
          have := (Bool.and_eq_true _ _).mp this
          rw [memBit_sdiffMask, memBit_one_shiftLeft]; refine Bool.and_eq_true _ _ |>.mpr ⟨this.1, ?_⟩
          by_cases hwx : w = x <;> simp [hwx] at this ⊢
        · rw [subsetMask_iff]; intro w hw
          rw [memBit_sdiffMask, memBit_one_shiftLeft]
          refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp (subset_unionAll hX'.1) w hw, ?_⟩
          by_cases hwx : w = x
          · subst hwx; rw [hXx] at hw; cases hw
          · simp [hwx]
      have hT_TX : strictSubsetMask T (T ||| X) = true := by
        refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_or_left _ _⟩
        intro heq
        have hTy : memBit y T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hT_mem).2 |>.2
        have hbit := congrArg (memBit y) heq
        rw [memBit_or, hTy, hXy] at hbit; cases hbit
      have hTX_eq_Cx : (T ||| X) = sdiffMask U (1 <<< x) := Classical.byContradiction fun hne_Cx => by
        have hCx_mem : maxAvoid F x ∈ F := maxAvoid_mem huc (by have := hle x; omega)
        rw [hCx] at hCx_mem
        have hCx_U : strictSubsetMask (sdiffMask U (1 <<< x)) U = true :=
          strictSubsetMask_iff.mpr ⟨by rw [← hCx]; exact maxAvoid_ne_univ huc hxU, subsetMask_sdiff_left U (1 <<< x)⟩
        have hch6 : StrictChain [A, B, T, T ||| X, sdiffMask U (1 <<< x), U] :=
          StrictChain.cons hAB (StrictChain.cons hBT (StrictChain.cons hT_TX
            (StrictChain.cons (strictSubsetMask_iff.mpr ⟨hne_Cx, hTX_sub_Cx⟩)
              (StrictChain.cons hCx_U (StrictChain.singleton U)))))
        have hc6 : ∀ m ∈ [A, B, T, T ||| X, sdiffMask U (1 <<< x), U], m ∈ F := fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm; · exact hAF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hBF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hTF
          rcases List.mem_cons.mp hm with rfl | hm; · exact huc _ hTF X hX'.1
          rcases List.mem_cons.mp hm with rfl | hm; · exact hCx_mem
          simp at hm; subst hm; exact unionAll_mem hneF huc
        have hbad := hH _ hc6 hch6; simp at hbad
      have hqCx : memBit q (sdiffMask U (1 <<< x)) = true := by
        rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp [hqU, hqx]
      rw [← hTX_eq_Cx, memBit_or, hqT, Bool.false_or] at hqCx
      exact List.mem_filter.mpr ⟨hX'.1, hqCx⟩
    let Lall := U :: (F.filter (fun A => memBit x A && !memBit y A) ++ F.filter (fun A => !memBit x A && memBit y A))
    have hL_nd : Lall.Nodup := by
      have hdisj_f : ∀ a ∈ F.filter (fun A => memBit x A && !memBit y A),
          ∀ b ∈ F.filter (fun A => !memBit x A && memBit y A), a ≠ b := by
        intro a ha b hb heq; subst heq
        have ha' := (Bool.and_eq_true _ _).mp (List.mem_filter.mp ha).2
        have hb' := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hb).2
        have hbx : memBit x a = false := by simpa using hb'.1
        rw [ha'.1] at hbx; cases hbx
      have hU_not1 : U ∉ F.filter (fun A => memBit x A && !memBit y A) := fun hin => by
        have := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hin).2 |>.2
        have hyF : memBit y U = false := by simpa using this
        rw [hyU] at hyF; cases hyF
      have hU_not2 : U ∉ F.filter (fun A => !memBit x A && memBit y A) := fun hin => by
        have := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hin).2 |>.1
        have hxF : memBit x U = false := by simpa using this
        rw [hxU] at hxF; cases hxF
      rw [List.nodup_cons, List.mem_append, List.nodup_append]
      exact ⟨not_or.mpr ⟨hU_not1, hU_not2⟩, hnd.filter _, hnd.filter _, hdisj_f⟩
    have hL_sub : ∀ a ∈ Lall, a ∈ F.filter (fun A => memBit q A) := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact List.mem_filter.mpr ⟨unionAll_mem hneF huc, hqU⟩
      · rcases List.mem_append.mp ha' with h1 | h2
        · exact h10_sub_q a h1
        · exact h01_sub_q a h2
    have hfq_lb := nodup_length_le_of_subset hL_nd hL_sub
    have hfq_le : freq F q ≤ t := hle q
    unfold freq at hfq_le
    simp only [Lall, List.length_cons, List.length_append] at hfq_lb
    have htlb := prop_t_ge_2n_sub_1 hF t hlen
    dsimp only [G] at *
    unfold avoidPair
    omega

theorem lem_P_coatoms_and_trace_normal {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))) :
    let U := unionAll F
    let T := topAvoidPair F x y
    let P := sdiffMask U T
    (∀ p, memBit p P = true → maxAvoid F p = sdiffMask U (1 <<< p)) ∧
    (∀ A ∈ F, (A &&& P) = 0 ∨ (∃ p, memBit p P = true ∧ (A &&& P) = sdiffMask P (1 <<< p)) ∨ (A &&& P) = P) := by
  intro U T P
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  have hxU' : memBit x U = true := hxU
  have hyU' : memBit y U = true := hyU
  have hP_bit : ∀ z q, memBit z (sdiffMask P (1 <<< q)) = (memBit z P && !(z == q)) := fun z q => by
    rw [memBit_sdiffMask, memBit_one_shiftLeft]
  let G := avoidPair F x y
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  obtain ⟨hT_mem, _hG_ge⟩ := topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne
  have hG_nd : G.Nodup := hnd.filter _
  have hG_ne : G ≠ [] := fun hem => by dsimp only [G] at hem; rw [hem] at hT_mem; cases hT_mem
  have hG_uc : UnionClosed G := avoidPair_unionClosed huc x y
  have hT_sub_U : subsetMask T (sdiffMask U ((1 <<< x) ||| (1 <<< y))) = true :=
    @topAvoidPair_subset_sdiff F x y
  have hnotH2 : ¬ HeightAtMost G 2 := fun hH2 =>
    hnonfull (topAvoidPair_eq_of_h2 hnd huc hxU hyU hne _hG_ge hT_mem hH2)
  obtain ⟨A, hA, B, hB, hAB, hBT⟩ := exists_three_chain_to_top hG_ne hG_uc hnotH2
  have hAF := (List.mem_filter.mp hA).1
  have hBF := (List.mem_filter.mp hB).1
  have hTF := (List.mem_filter.mp hT_mem).1
  have hTx : memBit x T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hT_mem).2 |>.1
  have hTy : memBit y T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp hT_mem).2 |>.2
  have hP_coat : ∀ p, memBit p P = true → maxAvoid F p = sdiffMask U (1 <<< p) := by
    intro p hpP
    rw [memBit_sdiffMask] at hpP
    have hp' := (Bool.and_eq_true _ _).mp hpP
    have hpU : memBit p U = true := hp'.1
    have hpT : memBit p T = false := by simpa using hp'.2
    have htf9 := lem_min5_t_ge_9 hF hlen
    by_cases hpx : p = x
    · subst hpx; exact thm_critical_coatom hF hlen hle hxK
    · by_cases hpy : p = y
      · subst hpy; exact thm_critical_coatom hF hlen hle hyK
      · have hxCp' : memBit x (maxAvoid F p) = true := crit_mem_maxAvoid hF hle hlen hxU hpU hfx (Ne.symm hpx)
        have hCp_mem : maxAvoid F p ∈ F := maxAvoid_mem huc (by have := hle p; omega)
        have hT_sub_Cp : subsetMask T (maxAvoid F p) = true := subset_maxAvoid hTF hpT
        have hT_Cp : strictSubsetMask T (maxAvoid F p) = true :=
          strictSubsetMask_iff.mpr ⟨(fun heq => by rw [← heq, hTx] at hxCp'; cases hxCp'), hT_sub_Cp⟩
        have hCp_sub_Up : subsetMask (maxAvoid F p) (sdiffMask U (1 <<< p)) = true := by
          rw [subsetMask_iff]; intro w hw
          rw [memBit_sdiffMask, memBit_one_shiftLeft]
          refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp (subset_unionAll hCp_mem) w hw, ?_⟩
          by_cases hwp : w = p
          · subst hwp; have := maxAvoid_avoid F w; rw [this] at hw; cases hw
          · simp [hwp]
        have hCpX : ∀ X ∈ F, memBit p X = true → (maxAvoid F p ||| X) = U := fun X hX hpX =>
          Classical.byContradiction fun hneU => by
            have hC_CX : strictSubsetMask (maxAvoid F p) (maxAvoid F p ||| X) = true :=
              strictSubsetMask_iff.mpr ⟨(fun heq => by
                have hb := congrArg (memBit p) heq; rw [memBit_or, maxAvoid_avoid F p, hpX] at hb; cases hb),
                subsetMask_or_left _ _⟩
            have hCX_U : strictSubsetMask (maxAvoid F p ||| X) U = true :=
              strictSubsetMask_iff.mpr ⟨hneU, subset_unionAll (huc _ hCp_mem X hX)⟩
            have hch6 : StrictChain [A, B, T, maxAvoid F p, maxAvoid F p ||| X, U] :=
              StrictChain.cons hAB (StrictChain.cons hBT (StrictChain.cons hT_Cp
                (StrictChain.cons hC_CX (StrictChain.cons hCX_U (StrictChain.singleton U)))))
            have hc6 : ∀ m ∈ [A, B, T, maxAvoid F p, maxAvoid F p ||| X, U], m ∈ F := fun m hm => by
              rcases List.mem_cons.mp hm with rfl | hm; · exact hAF
              rcases List.mem_cons.mp hm with rfl | hm; · exact hBF
              rcases List.mem_cons.mp hm with rfl | hm; · exact hTF
              rcases List.mem_cons.mp hm with rfl | hm; · exact hCp_mem
              rcases List.mem_cons.mp hm with rfl | hm; · exact huc _ hCp_mem X hX
              simp at hm; subst hm; exact unionAll_mem hneF huc
            have hbad := hH _ hc6 hch6; simp at hbad
        have hUp_sub_Cp : subsetMask (sdiffMask U (1 <<< p)) (maxAvoid F p) = true := by
          rw [subsetMask_iff]; intro q hq
          rw [memBit_sdiffMask, memBit_one_shiftLeft] at hq
          have hq' := (Bool.and_eq_true _ _).mp hq
          have hqp : q ≠ p := fun h => by subst h; simp at hq'
          exact Classical.byContradiction fun hqC => by
            simp only [Bool.not_eq_true] at hqC
            obtain ⟨X, hX, hdiff⟩ := lem_separating hF hpU hq'.1 hqp.symm
            cases hpX : memBit p X with
            | false =>
              have hsub_Cp := subset_maxAvoid hX hpX
              cases hqX : memBit q X with
              | false => exact hdiff (hpX.trans hqX.symm)
              | true => rw [memBit_of_subsetMask hsub_Cp hqX] at hqC; cases hqC
            | true =>
              have hu := hCpX X hX hpX
              have hbit := congrArg (memBit q) hu
              rw [memBit_or, hqC, hq'.1] at hbit
              cases hqX : memBit q X with
              | true => exact hdiff (hpX.trans hqX.symm)
              | false => rw [hqX] at hbit; cases hbit
        exact subsetMask_antisymm hCp_sub_Up hUp_sub_Cp
  refine ⟨hP_coat, ?_⟩
  intro A_mem hAM
  have htf9 := lem_min5_t_ge_9 hF hlen
  by_cases h0 : (A_mem &&& P) = 0
  · exact Or.inl h0
  · by_cases hP : (A_mem &&& P) = P
    · exact Or.inr (Or.inr hP)
    · refine Or.inr (Or.inl ?_)
      have hex_p : ∃ p, memBit p P = true ∧ memBit p (A_mem &&& P) = false := by
        exact Classical.byContradiction fun hnone => hP (mask_ext.mp fun w => by
          rw [memBit_and]
          cases hwP : memBit w P with
          | false => simp
          | true =>
            exact Classical.byContradiction fun hf => by
              have hwA : memBit w (A_mem &&& P) = false := by
                cases h : memBit w (A_mem &&& P) with
                | false => rfl
                | true => rw [memBit_and, hwP] at h; exact False.elim (hf h)
              exact hnone ⟨w, hwP, hwA⟩)
      rcases hex_p with ⟨p, hpP, hpAP⟩
      have hpA : memBit p A_mem = false := by
        rw [memBit_and, hpP, Bool.and_true] at hpAP; exact hpAP
      have hCp := hP_coat p hpP
      have hCp_mem : sdiffMask U (1 <<< p) ∈ F := hCp ▸ maxAvoid_mem huc (by have := hle p; omega)
      have hTA_sub_Cp : subsetMask (T ||| A_mem) (sdiffMask U (1 <<< p)) = true := by
        rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · have hwU := subsetMask_iff.mp (subset_unionAll hTF) w hw
          rw [memBit_sdiffMask, memBit_one_shiftLeft]
          refine Bool.and_eq_true _ _ |>.mpr ⟨hwU, ?_⟩
          by_cases hwp : w = p
          · subst hwp; have : memBit w P = true := hpP; rw [memBit_sdiffMask] at this
            have := (Bool.and_eq_true _ _).mp this |>.2; have hwT : memBit w T = false := by simpa using this
            rw [hw] at hwT; cases hwT
          · simp [hwp]
        · rw [memBit_sdiffMask, memBit_one_shiftLeft]
          refine Bool.and_eq_true _ _ |>.mpr ⟨subsetMask_iff.mp (subset_unionAll hAM) w hw, ?_⟩
          by_cases hwp : w = p
          · subst hwp; rw [hpA] at hw; cases hw
          · simp [hwp]
      have hT_TA : strictSubsetMask T (T ||| A_mem) = true := by
        refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_or_left _ _⟩
        intro heq
        apply h0
        apply mask_ext.mp; intro w; rw [memBit_and, memBit_zero]
        by_cases hwP : memBit w P = true
        · have hwT : memBit w T = false := by
            rw [memBit_sdiffMask] at hwP; simpa using (Bool.and_eq_true _ _).mp hwP |>.2
          have hwa0 : memBit w A_mem = false := by
            have hbit := congrArg (memBit w) heq
            rw [memBit_or, hwT, Bool.false_or] at hbit
            exact hbit.symm
          rw [hwa0]; rfl
        · have hwPf : memBit w P = false := Bool.eq_false_iff.mpr hwP
          rw [hwPf]; simp
      have hTA_eq_Cp : (T ||| A_mem) = sdiffMask U (1 <<< p) := Classical.byContradiction fun hne_Cp => by
        have hCp_U : strictSubsetMask (sdiffMask U (1 <<< p)) U = true :=
          strictSubsetMask_iff.mpr ⟨by rw [← hCp]; exact maxAvoid_ne_univ huc (by
            rw [memBit_sdiffMask] at hpP; exact (Bool.and_eq_true _ _).mp hpP |>.1),
            subsetMask_sdiff_left U (1 <<< p)⟩
        have hch6 : StrictChain [A, B, T, T ||| A_mem, sdiffMask U (1 <<< p), U] :=
          StrictChain.cons hAB (StrictChain.cons hBT (StrictChain.cons hT_TA
            (StrictChain.cons (strictSubsetMask_iff.mpr ⟨hne_Cp, hTA_sub_Cp⟩)
              (StrictChain.cons hCp_U (StrictChain.singleton U)))))
        have hc6 : ∀ m ∈ [A, B, T, T ||| A_mem, sdiffMask U (1 <<< p), U], m ∈ F := fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm; · exact hAF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hBF
          rcases List.mem_cons.mp hm with rfl | hm; · exact hTF
          rcases List.mem_cons.mp hm with rfl | hm; · exact huc _ hTF A_mem hAM
          rcases List.mem_cons.mp hm with rfl | hm; · exact hCp_mem
          simp at hm; subst hm; exact unionAll_mem hneF huc
        have hbad := hH _ hc6 hch6; simp at hbad
      refine ⟨p, hpP, mask_ext.mp fun w => ?_⟩
      have hP_bit : memBit w (sdiffMask P (1 <<< p)) = (memBit w P && !(w == p)) := by
        rw [memBit_sdiffMask, memBit_one_shiftLeft]
      rw [memBit_and, hP_bit]
      have hbit := congrArg (memBit w) hTA_eq_Cp
      rw [memBit_or, memBit_sdiffMask, memBit_one_shiftLeft] at hbit
      by_cases hwP : memBit w P = true
      · have hwT : memBit w T = false := by
          rw [memBit_sdiffMask] at hwP; simpa using (Bool.and_eq_true _ _).mp hwP |>.2
        have hwU : memBit w U = true := by
          rw [memBit_sdiffMask] at hwP; exact (Bool.and_eq_true _ _).mp hwP |>.1
        rw [hwT, Bool.false_or, hwU, Bool.true_and] at hbit
        simp [hwP, hbit]
      · have hwPf : memBit w P = false := Bool.eq_false_iff.mpr hwP
        rw [hwPf]; simp

/-! ## Layer Decomposition and Counting Identities (Tian Proposition `layer-count`) -/

def layerG (F : Family) (T P : Nat) : Family :=
  (F.filter (fun A => (A &&& P) == 0)).map (fun A => A &&& T)

def layerH (F : Family) (T P p : Nat) : Family :=
  (F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).map (fun A => A &&& T)

def layerW (F : Family) (T P : Nat) : Family :=
  (F.filter (fun A => (A &&& P) == P)).map (fun A => A &&& T)

theorem thm_three_trace_normal {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))) :
    let U := unionAll F
    let T := topAvoidPair F x y
    let P := sdiffMask U T
    let g := (layerG F T P).length
    let h := fun p => (layerH F T P p).length
    let w := (layerW F T P).length
    (∀ p, memBit p P = true → g + h p + freq F p = 2 * t) ∧
    F.length = g + ((maskElems P).map h).sum + w ∧
    ((Int.ofNat w) = (Int.ofNat (maskCard P) - 1) * Int.ofNat g - (Int.ofNat (maskCard P) - 2) * Int.ofNat t -
      ((maskElems P).map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum) ∧
    w ≥ 1 ∧
    UnionClosed (layerG F T P) ∧
    (∀ p, UnionClosed (layerH F T P p)) ∧
    UnionClosed (layerW F T P) ∧
    (∀ A ∈ layerG F T P, ∀ B ∈ layerW F T P, (A ||| B) ∈ layerW F T P) ∧
    (∀ p, memBit p P = true → ∀ A ∈ layerG F T P, ∀ B ∈ layerH F T P p, (A ||| B) ∈ layerH F T P p) ∧
    (∀ p, memBit p P = true → ∀ A ∈ layerH F T P p, ∀ B ∈ layerW F T P, (A ||| B) ∈ layerW F T P) ∧
    (∀ p q, memBit p P = true → memBit q P = true → p ≠ q →
      ∀ A ∈ layerH F T P p, ∀ B ∈ layerH F T P q, (A ||| B) ∈ layerW F T P) ∧
    (∀ S, S ∈ layerG F T P ↔ subsetMask S T = true ∧ S ∈ F) ∧
    (∀ p, memBit p P = true → ∀ S, S ∈ layerH F T P p ↔ subsetMask S T = true ∧ (S ||| sdiffMask P (1 <<< p)) ∈ F) ∧
    (∀ S, S ∈ layerW F T P ↔ subsetMask S T = true ∧ (S ||| P) ∈ F) ∧
    T ∈ layerG F T P ∧ (∀ p, memBit p P = true → T ∈ layerH F T P p) ∧ T ∈ layerW F T P ∧
    HeightAtMost (layerG F T P) 3 ∧ ¬ HeightAtMost (layerG F T P) 2 := by
  intro U T P g h w
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  have hxU' : memBit x U = true := hxU
  have hyU' : memBit y U = true := hyU
  have hP_bit : ∀ z q, memBit z (sdiffMask P (1 <<< q)) = (memBit z P && !(z == q)) := fun z q => by
    rw [memBit_sdiffMask, memBit_one_shiftLeft]
  have ⟨hP_coat, htraces⟩ := lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hH := hF.1.2.1
  have hTP_or : (T ||| P) = U := by
    apply mask_ext.mp; intro z; rw [memBit_or]
    dsimp only [P]; rw [memBit_sdiffMask]
    by_cases hzU : memBit z U = true
    · by_cases hzT : memBit z T = true
      · simp [hzU, hzT]
      · have hzTf : memBit z T = false := Bool.eq_false_iff.mpr hzT
        simp [hzU, hzTf]
    · have hzUf : memBit z U = false := Bool.eq_false_iff.mpr hzU
      have hTF : T ∈ F := (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).1
      have hzTf : memBit z T = false := by
        cases hzt : memBit z T with | false => rfl | true => exact False.elim (hzU (subsetMask_iff.mp (subset_unionAll hTF) z hzt))
      simp [hzUf, hzTf]
  have hTP_and : (T &&& P) = 0 := by
    apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
    dsimp only [P]; rw [memBit_sdiffMask]
    cases memBit z T <;> cases memBit z U <;> rfl
  have hsplit_A : ∀ A ∈ F, ((A &&& T) ||| (A &&& P)) = A ∧ subsetMask (A &&& T) T = true := by
    intro A hA
    refine ⟨mask_ext.mp fun z => ?_, subsetMask_and_right A T⟩
    rw [memBit_or, memBit_and, memBit_and]
    cases hzA : memBit z A with
    | false => simp
    | true =>
      have hzU := subsetMask_iff.mp (subset_unionAll hA) z hzA
      have hzTP := congrArg (memBit z) hTP_or
      rw [memBit_or] at hzTP
      rw [hzU] at hzTP
      simp [hzTP]
  have hG_iff : ∀ S, S ∈ layerG F T P ↔ subsetMask S T = true ∧ S ∈ F := by
    intro S
    unfold layerG; rw [List.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hA' := List.mem_filter.mp hA
      have hsp := hsplit_A A hA'.1
      have hAP0 : (A &&& P) = 0 := beq_iff_eq.mp hA'.2
      have hEq : (A &&& T) = A := by simpa [hAP0] using hsp.1
      exact ⟨hsp.2, by rw [hEq]; exact hA'.1⟩
    · rintro ⟨hST, hSF⟩
      have hSP0 : (S &&& P) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
        cases hzS : memBit z S with
        | false => simp
        | true =>
          have hzT := subsetMask_iff.mp hST z hzS
          have h0 := congrArg (memBit z) hTP_and
          rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h0
          rw [h0]; rfl
      have hST_eq : (S &&& T) = S := by
        apply mask_ext.mp; intro z; rw [memBit_and]
        cases hzS : memBit z S with | false => simp | true => simp [subsetMask_iff.mp hST z hzS]
      exact ⟨S, List.mem_filter.mpr ⟨hSF, beq_iff_eq.mpr hSP0⟩, hST_eq⟩
  have hH_iff : ∀ p, memBit p P = true → ∀ S, S ∈ layerH F T P p ↔ subsetMask S T = true ∧ (S ||| sdiffMask P (1 <<< p)) ∈ F := by
    intro p _ S
    unfold layerH; rw [List.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hA' := List.mem_filter.mp hA
      have hsp := hsplit_A A hA'.1
      have hAP : (A &&& P) = sdiffMask P (1 <<< p) := beq_iff_eq.mp hA'.2
      exact ⟨hsp.2, by rw [← hAP, hsp.1]; exact hA'.1⟩
    · rintro ⟨hST, hSF⟩
      have hSP0 : (S &&& P) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
        cases hzS : memBit z S with
        | false => simp
        | true =>
          have hzT := subsetMask_iff.mp hST z hzS
          have h0 := congrArg (memBit z) hTP_and
          rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h0
          rw [h0]; rfl
      let Q := sdiffMask P (1 <<< p)
      have hQT0 : (Q &&& T) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
        dsimp only [Q]; rw [memBit_sdiffMask]
        have h0 := congrArg (memBit z) hTP_and
        rw [memBit_and, memBit_zero] at h0
        cases hzp : memBit z P <;> cases hzT : memBit z T <;> simp [hzp, hzT] at h0 ⊢
      have hQP : (Q &&& P) = Q := by
        apply mask_ext.mp; intro z; rw [memBit_and]
        dsimp only [Q]; rw [memBit_sdiffMask]
        cases memBit z P <;> simp
      refine ⟨S ||| Q, List.mem_filter.mpr ⟨hSF, beq_iff_eq.mpr ?_⟩, ?_⟩
      · apply mask_ext.mp; intro z; rw [memBit_and, memBit_or]
        have hzSP := congrArg (memBit z) hSP0; rw [memBit_and, memBit_zero] at hzSP
        have hzQP := congrArg (memBit z) hQP; rw [memBit_and] at hzQP
        change ((memBit z S || memBit z Q) && memBit z P) = memBit z Q
        cases h1 : memBit z S <;> cases h2 : memBit z Q <;> cases h3 : memBit z P <;> simp [h1, h2, h3] at hzSP hzQP ⊢
      · apply mask_ext.mp; intro z; rw [memBit_and, memBit_or]
        have hzQT := congrArg (memBit z) hQT0; rw [memBit_and, memBit_zero] at hzQT
        have hzST := subsetMask_iff.mp hST z
        cases h1 : memBit z S <;> cases h2 : memBit z Q <;> cases h3 : memBit z T <;> simp [h1, h2, h3] at hzQT hzST ⊢ <;> exact hzST
  have hW_iff : ∀ S, S ∈ layerW F T P ↔ subsetMask S T = true ∧ (S ||| P) ∈ F := by
    intro S
    unfold layerW; rw [List.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hA' := List.mem_filter.mp hA
      have hsp := hsplit_A A hA'.1
      have hAP : (A &&& P) = P := beq_iff_eq.mp hA'.2
      exact ⟨hsp.2, by rw [← hAP, hsp.1]; exact hA'.1⟩
    · rintro ⟨hST, hSF⟩
      have hSP0 : (S &&& P) = 0 := by
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
        cases hzS : memBit z S with
        | false => simp
        | true =>
          have hzT := subsetMask_iff.mp hST z hzS
          have h0 := congrArg (memBit z) hTP_and
          rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h0
          rw [h0]; rfl
      refine ⟨S ||| P, List.mem_filter.mpr ⟨hSF, beq_iff_eq.mpr ?_⟩, ?_⟩
      · apply mask_ext.mp; intro z; rw [memBit_and, memBit_or]
        have hzSP := congrArg (memBit z) hSP0; rw [memBit_and, memBit_zero] at hzSP
        cases h1 : memBit z S <;> cases h2 : memBit z P <;> simp [h1, h2] at hzSP ⊢
      · apply mask_ext.mp; intro z; rw [memBit_and, memBit_or]
        have hzPT := congrArg (memBit z) hTP_and; rw [memBit_and, memBit_zero, Bool.and_comm] at hzPT
        have hzST := subsetMask_iff.mp hST z
        cases h1 : memBit z S <;> cases h2 : memBit z P <;> cases h3 : memBit z T <;> simp [h1, h2, h3] at hzPT hzST ⊢ <;> exact hzST
  -- Counting identities
  have htf9 := lem_min5_t_ge_9 hF hlen
  have hfreq_p : ∀ p, memBit p P = true → g + h p + freq F p = 2 * t := by
    intro p hpP
    have hsplit_p := freq_add_not_freq F p
    have hsub_av : ∀ A ∈ F.filter (fun A => !memBit p A),
        A ∈ F.filter (fun A => (A &&& P) == 0) ++ F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p)) := by
      intro A hA
      have hA' := List.mem_filter.mp hA
      have hpA : memBit p A = false := by simpa using hA'.2
      rw [List.mem_append]
      rcases htraces A hA'.1 with h0 | ⟨q, hqP, hqeq⟩ | hP
      · exact Or.inl (List.mem_filter.mpr ⟨hA'.1, beq_iff_eq.mpr h0⟩)
      · have hqp : q = p := Classical.byContradiction fun hne => by
          have h1 : memBit p (A &&& P) = false := by rw [memBit_and, hpA]; rfl
          rw [hqeq, hP_bit] at h1
          have hb : (memBit p P && !(p == q)) = false := h1
          rw [hpP, Bool.true_and] at hb
          exact hne (beq_iff_eq.mp (by simpa using hb)).symm
        subst hqp
        exact Or.inr (List.mem_filter.mpr ⟨hA'.1, beq_iff_eq.mpr hqeq⟩)
      · exfalso
        have h1 : memBit p (A &&& P) = false := by rw [memBit_and, hpA]; rfl
        rw [hP, hpP] at h1; cases h1
    have hrev_av : ∀ A ∈ F.filter (fun A => (A &&& P) == 0) ++ F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p)),
        A ∈ F.filter (fun A => !memBit p A) := by
      intro A hA
      rw [List.mem_append] at hA
      rcases hA with h0 | hq
      · have h0' := List.mem_filter.mp h0
        have heq := beq_iff_eq.mp h0'.2
        have h1 := congrArg (memBit p) heq
        rw [memBit_and, hpP, Bool.and_true, memBit_zero] at h1
        exact List.mem_filter.mpr ⟨h0'.1, by simp [h1]⟩
      · have hq' := List.mem_filter.mp hq
        have heq := beq_iff_eq.mp hq'.2
        have h1 := congrArg (memBit p) heq
        rw [memBit_and, hpP, Bool.and_true, memBit_sdiffMask, memBit_one_shiftLeft] at h1
        simp at h1
        exact List.mem_filter.mpr ⟨hq'.1, by simp [h1]⟩
    have hnd_app : (F.filter (fun A => (A &&& P) == 0) ++ F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd.filter _, hnd.filter _, ?_⟩
      intro a ha b hb heq; subst heq
      have ha0 := beq_iff_eq.mp (List.mem_filter.mp ha).2
      have hb1 := beq_iff_eq.mp (List.mem_filter.mp hb).2
      have h1 := congrArg (memBit p) (ha0.symm.trans hb1)
      rw [memBit_zero, memBit_sdiffMask, memBit_one_shiftLeft, hpP] at h1
      -- Wait 0 and P\{p} can only agree on p! Check P != 1<<<p since P >= 3 elements!
      -- Easier: any element A avoiding p avoids p anyway; wait in P \ {p} we need ANOTHER element q in P \ {p}, or check why 0 != sdiffMask P (1 <<< p)!
      -- Since k = maskCard P >= 3? Actually wait: (1 <<< x) ||| (1 <<< y) ⊆ P, wait what if x or y != p!
      have hxy_sub : subsetMask ((1 <<< x) ||| (1 <<< y)) P = true := by
        rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
        have hTx : memBit x T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.1
        have hTy : memBit y T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.2
        exact ⟨fun z hz => by rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; dsimp only [P]; rw [memBit_sdiffMask]; simp [hxU', hTx],
               fun z hz => by rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; dsimp only [P]; rw [memBit_sdiffMask]; simp [hyU', hTy]⟩
      have hex_q : ∃ q, memBit q P = true ∧ q ≠ p := by
        by_cases hpx : p = x
        · subst hpx; exact ⟨y, subsetMask_iff.mp hxy_sub y (by simp only [memBit_or, memBit_one_shiftLeft]; simp), Ne.symm hne⟩
        · exact ⟨x, subsetMask_iff.mp hxy_sub x (by simp only [memBit_or, memBit_one_shiftLeft]; simp), Ne.symm hpx⟩
      rcases hex_q with ⟨q, hqP, hqp⟩
      have h2 := congrArg (memBit q) (ha0.symm.trans hb1)
      rw [memBit_zero, memBit_sdiffMask, memBit_one_shiftLeft, hqP] at h2
      simp [beq_false_of_ne hqp] at h2
    have hlen_eq : (F.filter (fun A => !memBit p A)).length =
        (F.filter (fun A => (A &&& P) == 0) ++ F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length :=
      nodup_length_eq_of_iff (hnd.filter _) hnd_app fun A => ⟨hsub_av A, hrev_av A⟩
    rw [List.length_append] at hlen_eq
    have hg_len : g = (F.filter (fun A => (A &&& P) == 0)).length := List.length_map _
    have hh_len : h p = (F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length := List.length_map _
    rw [← hg_len, ← hh_len] at hlen_eq
    rw [hlen_eq, hlen] at hsplit_p
    omega
  -- Total partition count
  have hxy_sub_P : subsetMask ((1 <<< x) ||| (1 <<< y)) P = true := by
    rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
    have hTx : memBit x T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.1
    have hTy : memBit y T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.2
    exact ⟨fun z hz => by rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; dsimp only [P]; rw [memBit_sdiffMask]; simp [hxU', hTx],
           fun z hz => by rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; dsimp only [P]; rw [memBit_sdiffMask]; simp [hyU', hTy]⟩
  have hP_card2 : maskCard P ≥ 2 := by
    have h1 := maskCard_le_of_subset hxy_sub_P
    have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
      apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
      by_cases hzx : z = x <;> simp [hzx, hne]
    rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at h1
    exact h1
  have hH_disj : ∀ p q, memBit p P = true → memBit q P = true → p ≠ q →
      ∀ A, ((A &&& P) == sdiffMask P (1 <<< p)) = true →
           ((A &&& P) == sdiffMask P (1 <<< q)) = true → False := by
    intro p q hpP hqP hpq A h1 h2
    have heq := (beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2)
    have hbit := congrArg (memBit p) heq
    rw [hP_bit, hP_bit] at hbit
    simp [hpP, beq_false_of_ne hpq] at hbit
  have hF_count : F.length = g + ((maskElems P).map h).sum + w := by
    let parts : List (Nat → Bool) :=
      [fun A => (A &&& P) == 0] ++
      ((maskElems P).map (fun p => fun A => (A &&& P) == sdiffMask P (1 <<< p))) ++
      [fun A => (A &&& P) == P]
    -- Simpler: double-count or partition by List.filter_partition_length_sum with trace key!
    let traceKey : Nat → Nat := fun A =>
      if (A &&& P) == 0 then 0
      else if (A &&& P) == P then 1
      else 2 + ((maskElems P).find? (fun p => (A &&& P) == sdiffMask P (1 <<< p))).getD 0
    -- Even simpler: direct induction on (maskElems P)!
    have hsum_H : ∀ ps : List Nat, ps.Nodup → (∀ p ∈ ps, memBit p P = true) →
        ((F.filter (fun A => ps.any (fun p => (A &&& P) == sdiffMask P (1 <<< p)))).length =
          (ps.map (fun p => (F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length)).sum) := by
      intro ps hnd_ps hsub_ps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        have hnd_ps' := List.nodup_cons.mp hnd_ps
        have hp_mem : memBit p P = true := hsub_ps p (by simp)
        have hrec := ih hnd_ps'.2 (fun q hq => hsub_ps q (by simp [hq]))
        have hsp := length_filter_add_not (F.filter (fun A => ((A &&& P) == sdiffMask P (1 <<< p)) || rest.any (fun q => (A &&& P) == sdiffMask P (1 <<< q))))
          (fun A => (A &&& P) == sdiffMask P (1 <<< p))
        have hf1 : ((F.filter (fun A => ((A &&& P) == sdiffMask P (1 <<< p)) || rest.any (fun q => (A &&& P) == sdiffMask P (1 <<< q)))).filter
            (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length =
            (F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length := by
          congr 1; rw [List.filter_filter]; apply List.filter_congr; intro A _
          cases h1 : ((A &&& P) == sdiffMask P (1 <<< p)) <;> simp
        have hf2 : ((F.filter (fun A => ((A &&& P) == sdiffMask P (1 <<< p)) || rest.any (fun q => (A &&& P) == sdiffMask P (1 <<< q)))).filter
            (fun A => !((A &&& P) == sdiffMask P (1 <<< p)))).length =
            (F.filter (fun A => rest.any (fun q => (A &&& P) == sdiffMask P (1 <<< q)))).length := by
          congr 1; rw [List.filter_filter]; apply List.filter_congr; intro A _
          cases h1 : ((A &&& P) == sdiffMask P (1 <<< p))
          · simp
          · simp only [Bool.not_true, Bool.false_and]
            cases h2 : rest.any (fun q => (A &&& P) == sdiffMask P (1 <<< q)) with
            | false => rfl
            | true =>
              exfalso
              rw [List.any_eq_true] at h2
              rcases h2 with ⟨q, hq_rest, h2⟩
              have hne_pq : p ≠ q := fun h => hnd_ps'.1 (h ▸ hq_rest)
              exact hH_disj p q hp_mem (hsub_ps q (by simp [hq_rest])) hne_pq A h1 h2
        simp only [List.any_cons, List.map_cons, List.sum_cons] at hrec ⊢
        omega
    have hH_tot := hsum_H (maskElems P) (maskElems_nodup P) (fun p hp => mem_maskElems.mp hp)
    have hsp1 := length_filter_add_not F (fun A => (A &&& P) == 0)
    have hsp2 := length_filter_add_not (F.filter (fun A => !((A &&& P) == 0))) (fun A => (A &&& P) == P)
    have heq_W : (F.filter (fun A => !((A &&& P) == 0))).filter (fun A => (A &&& P) == P) =
        F.filter (fun A => (A &&& P) == P) := by
      rw [List.filter_filter]; apply List.filter_congr; intro A _
      cases hAP : (A &&& P) == P
      · simp
      · have h0P : (A &&& P) = P := beq_iff_eq.mp hAP
        have hP_ne0 : P ≠ 0 := by
          intro h0
          have h1 := maskCard_le_of_subset hxy_sub_P
          rw [h0, maskCard_zero] at h1
          have h2 : maskCard ((1 <<< x) ||| (1 <<< y)) ≥ 1 := by
            have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
              apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
              by_cases hzx : z = x <;> simp [hzx, hne]
            rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft]; omega
          omega
        simp [h0P, hP_ne0]
    have heq_H : (F.filter (fun A => !((A &&& P) == 0))).filter (fun A => !((A &&& P) == P)) =
        F.filter (fun A => (maskElems P).any (fun p => (A &&& P) == sdiffMask P (1 <<< p))) := by
      rw [List.filter_filter]; apply List.filter_congr; intro A hA
      rcases htraces A hA with h0 | ⟨p, hpP, hpeq⟩ | hP
      · have h0' : (A &&& P) = 0 := h0
        cases hany : (maskElems P).any (fun p => (A &&& P) == sdiffMask P (1 <<< p))
        · simp [h0']
        · exfalso
          rw [List.any_eq_true] at hany; rcases hany with ⟨p, hp, heq⟩
          have h1 := h0'.symm.trans (beq_iff_eq.mp heq)
          have hp' := mem_maskElems.mp hp
          have hsub : ∃ q, memBit q P = true ∧ q ≠ p := by
            by_cases hpx : p = x
            · exact ⟨y, subsetMask_iff.mp hxy_sub_P y (by simp only [memBit_or, memBit_one_shiftLeft]; simp), by intro h; exact hne (hpx ▸ h.symm)⟩
            · exact ⟨x, subsetMask_iff.mp hxy_sub_P x (by simp only [memBit_or, memBit_one_shiftLeft]; simp), Ne.symm hpx⟩
          rcases hsub with ⟨q, hqP, hqp⟩
          have hb := congrArg (memBit q) h1
          rw [memBit_zero, hP_bit, hqP] at hb
          simp [beq_false_of_ne hqp] at hb
      · have hne0 : (A &&& P) ≠ 0 := by
          intro h0
          have hsub : ∃ q, memBit q P = true ∧ q ≠ p := by
            by_cases hpx : p = x
            · exact ⟨y, subsetMask_iff.mp hxy_sub_P y (by simp only [memBit_or, memBit_one_shiftLeft]; simp), by intro h; exact hne (hpx ▸ h.symm)⟩
            · exact ⟨x, subsetMask_iff.mp hxy_sub_P x (by simp only [memBit_or, memBit_one_shiftLeft]; simp), Ne.symm hpx⟩
          rcases hsub with ⟨q, hqP, hqp⟩
          have hb := congrArg (memBit q) (h0.symm.trans hpeq)
          rw [memBit_zero, hP_bit, hqP] at hb
          simp [beq_false_of_ne hqp] at hb
        have hneP : (A &&& P) ≠ P := by
          intro hP'
          have hb := congrArg (memBit p) (hP'.symm.trans hpeq)
          rw [hP_bit, hpP] at hb
          simp at hb
        have hany : (maskElems P).any (fun q => (A &&& P) == sdiffMask P (1 <<< q)) = true :=
          List.any_eq_true.mpr ⟨p, mem_maskElems.mpr hpP, beq_iff_eq.mpr hpeq⟩
        simp [hne0, hneP, hany]
      · have hP' : (A &&& P) = P := hP
        cases hany : (maskElems P).any (fun p => (A &&& P) == sdiffMask P (1 <<< p))
        · simp [hP']
        · exfalso
          rw [List.any_eq_true] at hany; rcases hany with ⟨p, hp, heq⟩
          have hp' := mem_maskElems.mp hp
          have hb := congrArg (memBit p) (hP'.symm.trans (beq_iff_eq.mp heq))
          rw [hP_bit, hp'] at hb
          simp at hb
    rw [heq_W, heq_H, hH_tot] at hsp2
    have hg_len : g = (F.filter (fun A => (A &&& P) == 0)).length := List.length_map _
    have hw_len : w = (F.filter (fun A => (A &&& P) == P)).length := List.length_map _
    have hh_map : (maskElems P).map h = (maskElems P).map (fun p => (F.filter (fun A => (A &&& P) == sdiffMask P (1 <<< p))).length) :=
      List.map_congr_left fun p _ => List.length_map _
    rw [hh_map]
    omega
  have hw_int : (Int.ofNat w) = (Int.ofNat (maskCard P) - 1) * Int.ofNat g - (Int.ofNat (maskCard P) - 2) * Int.ofNat t -
      ((maskElems P).map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum := by
    -- Sum g + h p + freq F p = 2 * t over p in maskElems P
    have hsum_rel : ((maskElems P).map (fun p => Int.ofNat (h p))).sum =
        Int.ofNat (maskCard P) * (Int.ofNat t - Int.ofNat g) +
        ((maskElems P).map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum := by
      have hid : ∀ ps : List Nat, (∀ p ∈ ps, memBit p P = true) →
          (ps.map (fun p => Int.ofNat (h p))).sum =
          Int.ofNat ps.length * (Int.ofNat t - Int.ofNat g) +
          (ps.map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum := by
        intro ps hps
        induction ps with
        | nil => simp
        | cons p rest ih =>
          have h1 := hfreq_p p (hps p (by simp))
          have hrec := ih (fun q hq => hps q (by simp [hq]))
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hrec ⊢
          have hcast : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := by simp only [Int.ofNat_eq_natCast]; omega
          rw [hcast]
          grind
      exact hid (maskElems P) (fun p hp => mem_maskElems.mp hp)
    have hsum_cast : (Int.ofNat ((maskElems P).map h).sum) = ((maskElems P).map (fun p => Int.ofNat (h p))).sum := by
      induction maskElems P with
      | nil => simp
      | cons p rest ih => simp only [List.map_cons, List.sum_cons, Int.ofNat_eq_natCast] at ih ⊢; omega
    have hlen2t : Int.ofNat F.length = 2 * Int.ofNat t := by simp only [Int.ofNat_eq_natCast]; omega
    have hF_int : Int.ofNat F.length = Int.ofNat g + Int.ofNat ((maskElems P).map h).sum + Int.ofNat w := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hsum_cast, hsum_rel] at hF_int
    grind
  have hT_memF : T ∈ F := (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).1
  have hT_subT : subsetMask T T = true := subsetMask_refl T
  have hT_G : T ∈ layerG F T P := (hG_iff T).mpr ⟨hT_subT, hT_memF⟩
  have hT_H : ∀ p, memBit p P = true → T ∈ layerH F T P p := fun p hpP => by
    apply (hH_iff p hpP T).mpr ⟨hT_subT, ?_⟩
    have hCp := hP_coat p hpP
    have hCp_mem : sdiffMask U (1 <<< p) ∈ F := hCp ▸ maxAvoid_mem huc (by have := hle p; omega)
    have h_eq : (T ||| sdiffMask P (1 <<< p)) = sdiffMask U (1 <<< p) := by
      apply mask_ext.mp; intro z; rw [memBit_or, hP_bit]
      dsimp only [P]; simp only [memBit_sdiffMask, memBit_one_shiftLeft]
      have hzTU : memBit z T = true → memBit z U = true := subsetMask_iff.mp (subset_unionAll hT_memF) z
      by_cases hzp : z = p
      · subst hzp
        have hTp : memBit z T = false := by
          rw [memBit_sdiffMask] at hpP; simpa using (Bool.and_eq_true _ _).mp hpP |>.2
        have hUp : memBit z U = true := by
          rw [memBit_sdiffMask] at hpP; exact (Bool.and_eq_true _ _).mp hpP |>.1
        simp [hTp, hUp]
      · cases hzt : memBit z T with
        | false => cases memBit z U <;> simp
        | true => simp [hzTU hzt, hzp]
    rwa [h_eq]
  have hT_W : T ∈ layerW F T P := (hW_iff T).mpr ⟨hT_subT, hTP_or.symm ▸ unionAll_mem hneF huc⟩
  have hw_ge1 : w ≥ 1 := List.length_pos_of_mem hT_W
  have hG_uc : UnionClosed (layerG F T P) := by
    intro A hA B hB
    obtain ⟨hAT, hAF⟩ := (hG_iff A).mp hA
    obtain ⟨hBT, hBF⟩ := (hG_iff B).mp hB
    exact (hG_iff (A ||| B)).mpr ⟨or_subsetMask_iff.mpr ⟨hAT, hBT⟩, huc A hAF B hBF⟩
  have hH_uc : ∀ p, UnionClosed (layerH F T P p) := by
    intro p A hA B hB
    unfold layerH at hA hB ⊢; rw [List.mem_map] at hA hB ⊢
    rcases hA with ⟨A0, hA0, rfl⟩
    rcases hB with ⟨B0, hB0, rfl⟩
    have hA0' := List.mem_filter.mp hA0
    have hB0' := List.mem_filter.mp hB0
    have heqA := beq_iff_eq.mp hA0'.2
    have heqB := beq_iff_eq.mp hB0'.2
    refine ⟨A0 ||| B0, List.mem_filter.mpr ⟨huc A0 hA0'.1 B0 hB0'.1, beq_iff_eq.mpr ?_⟩, ?_⟩
    · apply mask_ext.mp; intro z; rw [memBit_and, memBit_or]
      have h1 := congrArg (memBit z) heqA; rw [memBit_and] at h1
      have h2 := congrArg (memBit z) heqB; rw [memBit_and] at h2
      have hdist : ∀ a b c : Bool, ((a || b) && c) = (a && c || b && c) := fun a b c => by
        cases a <;> cases b <;> cases c <;> rfl
      rw [hdist, h1, h2, Bool.or_self]
    · apply mask_ext.mp; intro z; simp only [memBit_and, memBit_or]
      cases memBit z A0 <;> cases memBit z B0 <;> cases memBit z T <;> rfl
  have hW_uc : UnionClosed (layerW F T P) := by
    intro A hA B hB
    obtain ⟨hAT, hAF⟩ := (hW_iff A).mp hA
    obtain ⟨hBT, hBF⟩ := (hW_iff B).mp hB
    refine (hW_iff (A ||| B)).mpr ⟨or_subsetMask_iff.mpr ⟨hAT, hBT⟩, ?_⟩
    have heq : ((A ||| B) ||| P) = ((A ||| P) ||| (B ||| P)) := by
      apply mask_ext.mp; intro z; simp only [memBit_or]; cases memBit z A <;> cases memBit z B <;> cases memBit z P <;> rfl
    rw [heq]; exact huc _ hAF _ hBF
  have hGW : ∀ A ∈ layerG F T P, ∀ B ∈ layerW F T P, (A ||| B) ∈ layerW F T P := by
    intro A hA B hB
    obtain ⟨hAT, hAF⟩ := (hG_iff A).mp hA
    obtain ⟨hBT, hBF⟩ := (hW_iff B).mp hB
    refine (hW_iff (A ||| B)).mpr ⟨or_subsetMask_iff.mpr ⟨hAT, hBT⟩, ?_⟩
    have heq : ((A ||| B) ||| P) = (A ||| (B ||| P)) := Nat.or_assoc A B P
    rw [heq]; exact huc A hAF _ hBF
  have hGH : ∀ p, memBit p P = true → ∀ A ∈ layerG F T P, ∀ B ∈ layerH F T P p, (A ||| B) ∈ layerH F T P p := by
    intro p hpP A hA B hB
    obtain ⟨hAT, hAF⟩ := (hG_iff A).mp hA
    obtain ⟨hBT, hBF⟩ := (hH_iff p hpP B).mp hB
    refine (hH_iff p hpP (A ||| B)).mpr ⟨or_subsetMask_iff.mpr ⟨hAT, hBT⟩, ?_⟩
    rw [Nat.or_assoc]; exact huc A hAF _ hBF
  have hHW : ∀ p, memBit p P = true → ∀ A ∈ layerH F T P p, ∀ B ∈ layerW F T P, (A ||| B) ∈ layerW F T P := by
    intro p hpP A hA B hB
    obtain ⟨hAT, hAF⟩ := (hH_iff p hpP A).mp hA
    obtain ⟨hBT, hBF⟩ := (hW_iff B).mp hB
    refine (hW_iff (A ||| B)).mpr ⟨or_subsetMask_iff.mpr ⟨hAT, hBT⟩, ?_⟩
    have hQP : (sdiffMask P (1 <<< p) ||| P) = P := by
      apply mask_ext.mp; intro z; rw [memBit_or, memBit_sdiffMask]; cases memBit z P <;> simp
    have heq : ((A ||| B) ||| P) = ((A ||| sdiffMask P (1 <<< p)) ||| (B ||| P)) := by
      apply mask_ext.mp; intro z; simp only [memBit_or, memBit_sdiffMask]
      cases memBit z A <;> cases memBit z B <;> cases memBit z P <;> cases memBit z (1 <<< p) <;> rfl
    rw [heq]; exact huc _ hAF _ hBF
  have hHHW : ∀ p q, memBit p P = true → memBit q P = true → p ≠ q →
      ∀ A ∈ layerH F T P p, ∀ B ∈ layerH F T P q, (A ||| B) ∈ layerW F T P := by
    intro p q hpP hqP hpq A hA B hB
    obtain ⟨hAT, hAF⟩ := (hH_iff p hpP A).mp hA
    obtain ⟨hBT, hBF⟩ := (hH_iff q hqP B).mp hB
    refine (hW_iff (A ||| B)).mpr ⟨or_subsetMask_iff.mpr ⟨hAT, hBT⟩, ?_⟩
    have hPQ : (sdiffMask P (1 <<< p) ||| sdiffMask P (1 <<< q)) = P := by
      apply mask_ext.mp; intro z
      rw [memBit_or, hP_bit, hP_bit]
      by_cases hzp : z = p
      · subst hzp; cases memBit z P <;> simp [beq_false_of_ne hpq]
      · cases memBit z P <;> simp [hzp]
    have heq : ((A ||| B) ||| P) = ((A ||| sdiffMask P (1 <<< p)) ||| (B ||| sdiffMask P (1 <<< q))) := by
      apply mask_ext.mp; intro z
      have h1 := congrArg (memBit z) hPQ
      simp only [memBit_or] at h1 ⊢
      rw [← h1]
      cases memBit z A <;> cases memBit z B <;> cases memBit z (sdiffMask P (1 <<< p)) <;> cases memBit z (sdiffMask P (1 <<< q)) <;> rfl
    rw [heq]; exact huc _ hAF _ hBF
  have hG_H3 : HeightAtMost (layerG F T P) 3 := by
    intro c hc hch
    exact Classical.byContradiction fun hgt => by
      have hCp := hP_coat x (by
        have hTx : memBit x (topAvoidPair F x y) = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.1
        rw [memBit_sdiffMask]; exact Bool.and_eq_true _ _ |>.mpr ⟨hxU, by simp [hTx]⟩)
      have hCx_mem : sdiffMask U (1 <<< x) ∈ F := hCp ▸ maxAvoid_mem huc (by have := hle x; omega)
      have hc_last : ∀ A ∈ c, strictSubsetMask A (sdiffMask U (1 <<< x)) = true := fun A hAc => by
        obtain ⟨hAT, _⟩ := (hG_iff A).mp (hc A hAc)
        refine strictSubsetMask_iff.mpr ⟨?_, subsetMask_trans hAT (by
          rw [subsetMask_iff]; intro z hzT
          have hzU := subsetMask_iff.mp (subset_unionAll hT_memF) z hzT
          rw [memBit_sdiffMask, memBit_one_shiftLeft]
          refine Bool.and_eq_true _ _ |>.mpr ⟨hzU, ?_⟩
          by_cases hzx : z = x
          · subst hzx
            have hTx : memBit z T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.1
            rw [hzT] at hTx; cases hTx
          · simp [hzx])⟩
        intro heq
        have hTy : memBit y T = false := by simpa using (Bool.and_eq_true _ _).mp (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).2 |>.2
        have hyS : memBit y (sdiffMask U (1 <<< x)) = true := by rw [memBit_sdiffMask, memBit_one_shiftLeft]; simp [hyU', hne.symm]
        rw [← heq] at hyS
        have hyT := subsetMask_iff.mp hAT y hyS
        rw [hyT] at hTy; cases hTy
      have hCx_U : strictSubsetMask (sdiffMask U (1 <<< x)) U = true :=
        strictSubsetMask_iff.mpr ⟨by rw [← hCp]; exact maxAvoid_ne_univ huc hxU, subsetMask_sdiff_left U (1 <<< x)⟩
      have hch' : StrictChain (c ++ [sdiffMask U (1 <<< x), U]) := by
        clear hgt
        induction hch with
        | nil => exact StrictChain.cons hCx_U (StrictChain.singleton U)
        | singleton => exact StrictChain.cons (hc_last _ (by simp)) (StrictChain.cons hCx_U (StrictChain.singleton U))
        | cons h12 _ ih => exact StrictChain.cons h12 (ih (fun A hA => hc A (List.mem_cons_of_mem _ hA)) (fun A hA => hc_last A (List.mem_cons_of_mem _ hA)))
      have hc_inF : ∀ m ∈ c ++ [sdiffMask U (1 <<< x), U], m ∈ F := fun m hm => by
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact ((hG_iff m).mp (hc m hm1)).2
        · rcases List.mem_cons.mp hm2 with rfl | hm3
          · exact hCx_mem
          · simp at hm3; subst hm3; exact unionAll_mem hneF huc
      have hbad := hH _ hc_inF hch'
      rw [List.length_append] at hbad; simp at hbad; omega
  have hG_notH2 : ¬ HeightAtMost (layerG F T P) 2 := by
    intro hH2
    apply hnonfull
    refine topAvoidPair_eq_of_h2 hnd huc hxU hyU hne (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).2
      (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1 ?_
    intro c hc hch
    apply hH2 c (fun A hA => (hG_iff A).mpr ⟨by
      have hA' := List.mem_filter.mp (hc A hA)
      have hAx : memBit x A = false := by simpa using (Bool.and_eq_true _ _).mp hA'.2 |>.1
      have hAy : memBit y A = false := by simpa using (Bool.and_eq_true _ _).mp hA'.2 |>.2
      exact subset_unionAll (hc A hA), (List.mem_filter.mp (hc A hA)).1⟩) hch
  exact ⟨hfreq_p, hF_count, hw_int, hw_ge1, hG_uc, hH_uc, hW_uc, hGW, hGH, hHW, hHHW, hG_iff, hH_iff, hW_iff, hT_G, hT_H, hT_W, hG_H3, hG_notH2⟩




