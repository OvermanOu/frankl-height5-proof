import FranklHeight5.TianContract
import FranklHeight5.Pillar1

/-!
# Pillar 1 Bridge: Complete Unconditional Extinction of Nonfull Critical Pairs

Connects set-family properties of any `MinimalCounterexample 5 F` (`F : Family`) to
the exact algebraic Farkas certificates in `FranklHeight5.Pillar1`:
- `lem_p1_n21c_k_ge_4`: `|K| >= 4` whenever a nonfull critical pair exists
- `lem_p1_n32a_coatoms_in_W`: `D_q^* = empty` and `w >= r + 1` for every nonfull pair
- `layer_freq_id` & `layerH_ie_id`: exact 3-layer frequency and two-variable IE identities
- `lem_p1_n34a_collision_ub`: unconditional collision-injection bound (`N34a`)
- `lem_p1_all_ft` & `lem_p1_m_eq_0`: `T ∩ K = empty` for a min-`g` nonfull pair (`N33a`)
- `thm_all_pairs_full_top`: prefix EQ induction forces `g = 1 < 5`, eliminating all nonfull pairs
-/

namespace FranklHeight5

/-! ## Local List & Integer Helpers -/

theorem int_ofNat_add_p1 (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem natCast_sub_int_p1 {a b : Nat} (h : b ≤ a) : (↑(a - b) : Int) = ↑a - ↑b := by omega

private theorem nodup_filter_eq_singleton_p1 {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {x : α} (hx : x ∈ L) (p : α → Bool)
    (hp : ∀ y ∈ L, p y = true → y = x) (hpx : p x = true) : L.filter p = [x] := by
  have hmem : x ∈ L.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
  cases hf : L.filter p with
  | nil => rw [hf] at hmem; cases hmem
  | cons a t =>
    have hmem_a : a ∈ L.filter p := by rw [hf]; simp
    have ha : a = x := hp a (List.mem_filter.mp hmem_a).1 (List.mem_filter.mp hmem_a).2
    subst ha
    cases t with
    | nil => rfl
    | cons b _ =>
      exfalso
      have hmem_b : b ∈ L.filter p := by rw [hf]; simp
      have hb' := List.mem_filter.mp hmem_b
      have hb : b = a := hp b hb'.1 hb'.2
      exact (List.nodup_cons.mp (hf ▸ hnd.filter _)).1 (by simp [hb])

theorem sum_filter_add_not_p1 {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    ((L.filter p).map f).sum + ((L.filter (fun x => !p x)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

theorem list_sum_nat_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

theorem list_sum_nat_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_nat_const {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem list_sum_int_ofNat {α : Type} (L : List α) (f : α → Nat) :
    ((L.map (fun x => Int.ofNat (f x))).sum) = Int.ofNat ((L.map f).sum) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, int_ofNat_add_p1]

theorem list_min_elem_nat (L : List Nat) (hne : L ≠ []) (score : Nat → Nat) :
    ∃ x ∈ L, ∀ y ∈ L, score x ≤ score y := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b s =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases h : score a ≤ score m
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact Nat.le_refl _
        · exact Nat.le_trans h (hmin y hyt)
      · refine ⟨m, by simp [hm], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

theorem list_max_elem_nat (L : List Nat) (hne : L ≠ []) (score : Nat → Nat) :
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

theorem exists_min_pair_nat {α : Type} (L : List α) (hne : L ≠ []) (score : α → Nat) :
    ∃ x ∈ L, ∀ y ∈ L, score x ≤ score y := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b s =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases h : score a ≤ score m
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact Nat.le_refl _
        · exact Nat.le_trans h (hmin y hyt)
      · refine ⟨m, by simp [hm], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private theorem exists_three_chain_of_not_h2 {G : Family} (hnot : ¬ HeightAtMost G 2) :
    ∃ A1 ∈ G, ∃ A2 ∈ G, ∃ A3 ∈ G, strictSubsetMask A1 A2 = true ∧ strictSubsetMask A2 A3 = true := by
  have hex : ∃ c, (∀ m ∈ c, m ∈ G) ∧ StrictChain c ∧ c.length > 2 :=
    Classical.byContradiction fun hnone => hnot fun c hc hch =>
      Classical.byContradiction fun hgt => hnone ⟨c, hc, hch, by omega⟩
  rcases hex with ⟨c, hc, hch, hlen⟩
  cases hch with
  | nil => simp at hlen
  | singleton => simp at hlen
  | @cons A1 A2 t h12 hch2 =>
    cases hch2 with
    | singleton => simp at hlen
    | @cons _ A3 t2 h23 _ =>
      exact ⟨A1, hc A1 (by simp), A2, hc A2 (by simp), A3, hc A3 (by simp), h12, h23⟩

private def prodPairs (L1 L2 : List Nat) : List (Nat × Nat) :=
  match L1 with
  | [] => []
  | u :: us => L2.map (fun v => (u, v)) ++ prodPairs us L2

private theorem mem_prodPairs {L1 L2 : List Nat} {p : Nat × Nat} :
    p ∈ prodPairs L1 L2 ↔ p.1 ∈ L1 ∧ p.2 ∈ L2 := by
  induction L1 with
  | nil => simp [prodPairs]
  | cons u us ih =>
    simp only [prodPairs, List.mem_append, List.mem_map, List.mem_cons, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, hv⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨(rfl | h1), h2⟩
      · exact Or.inl ⟨p.2, h2, by cases p; rfl⟩
      · exact Or.inr ⟨h1, h2⟩

/-! ## Nonfull Pair Basic Setup and Nodup Layers -/

theorem nonfull_dims {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))) :
    let U := unionAll F
    let T := topAvoidPair F x y
    let P := sdiffMask U T
    let g := (layerG F T P).length
    maskCard P ≥ 3 ∧ maskCard T ≥ 4 ∧ maskCard U = maskCard T + maskCard P ∧
    g = (avoidPair F x y).length ∧ g ≥ maskCard U ∧ t - g ≥ 1 ∧
    (layerG F T P).Nodup ∧ (∀ p, (layerH F T P p).Nodup) ∧ (layerW F T P).Nodup ∧
    memBit x P = true ∧ memBit y P = true ∧ subsetMask T U = true ∧
    (T &&& P) = 0 ∧ (T ||| P) = U := by
  intro U T P g
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have hno := hF.1.1.2.2.1
  have huc := hF.1.1.2.2.2
  have ⟨hxU, hfx⟩ := (memBit_critMask_iff F t x).mp hxK
  have ⟨hyU, hfy⟩ := (memBit_critMask_iff F t y).mp hyK
  have hT_memF : T ∈ F := (List.mem_filter.mp (topAvoidPair_mem hF hlen hle hxU hyU hfx hfy hne).1).1
  have hTU : subsetMask T U = true := subset_unionAll hT_memF
  have hn_eq : maskCard U = maskCard T + maskCard P := by
    have hs := maskCard_sdiff hTU
    dsimp only [P] at hs ⊢; omega
  have hTP_disj : (T &&& P) = 0 := by
    apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]; dsimp [P]; rw [memBit_sdiffMask]
    cases memBit z T <;> cases memBit z U <;> rfl
  have hTP_or : (T ||| P) = U := by
    apply mask_ext.mp; intro z; rw [memBit_or]; dsimp [P]; rw [memBit_sdiffMask]
    by_cases hzT : memBit z T = true
    · simp [hzT, subsetMask_iff.mp hTU z hzT]
    · cases memBit z U <;> simp [hzT]
  have hT_sub_xy : subsetMask T (sdiffMask U ((1 <<< x) ||| (1 <<< y))) = true :=
    @topAvoidPair_subset_sdiff F x y
  have hxy_sub_P : subsetMask ((1 <<< x) ||| (1 <<< y)) P = true := by
    rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
    constructor <;> intro w hw
    · rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw
      rw [memBit_sdiffMask]
      cases hwT : memBit w T with
      | false => dsimp only [U]; simp [hxU]
      | true =>
        exfalso
        have h1 := subsetMask_iff.mp hT_sub_xy w hwT
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft] at h1; simp at h1
    · rw [memBit_one_shiftLeft] at hw; simp at hw; subst hw
      rw [memBit_sdiffMask]
      cases hwT : memBit w T with
      | false => dsimp only [U]; simp [hyU]
      | true =>
        exfalso
        have h1 := subsetMask_iff.mp hT_sub_xy w hwT
        rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at h1; simp at h1
  have hxP : memBit x P = true := subsetMask_iff.mp hxy_sub_P x (by simp [memBit_or, memBit_one_shiftLeft])
  have hyP : memBit y P = true := subsetMask_iff.mp hxy_sub_P y (by simp [memBit_or, memBit_one_shiftLeft])
  have hk3 : maskCard P ≥ 3 := by
    have hst : strictSubsetMask ((1 <<< x) ||| (1 <<< y)) P = true := strictSubsetMask_iff.mpr ⟨by
      intro heq
      apply hnonfull
      apply mask_ext.mp; intro z
      have hT_bit := congrArg (memBit z) heq
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft] at hT_bit
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft]
      cases hzU : memBit z U <;> cases hzT : memBit z T <;> cases hzx : (z == x) <;> cases hzy : (z == y)
      all_goals try rfl
      all_goals try (exfalso; have h1 := subsetMask_iff.mp hT_sub_xy z hzT; rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, hzx, hzy] at h1; simp at h1)
      all_goals try (exfalso; have := subsetMask_iff.mp hTU z hzT; rw [hzU] at this; cases this)
      all_goals simp [hzU, hzT, hzx, hzy] at hT_bit, hxy_sub_P⟩
    have hlt := maskCard_lt_of_strictSubset hst
    have hdisj : ((1 <<< x) &&& (1 <<< y)) = 0 := by
      apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
      by_cases hzx : z = x <;> simp [hzx, hne]
    rw [maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hlt
    omega
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
  have hG_notH2 := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hr4 : maskCard T ≥ 4 := by
    obtain ⟨A1, hA1, A2, hA2, A3, hA3, h12, h23⟩ := exists_three_chain_of_not_h2 hG_notH2
    have hA1F : A1 ∈ F := (hG_iff A1).mp hA1 |>.2
    have hA3T : subsetMask A3 T = true := (hG_iff A3).mp hA3 |>.1
    have hc1 : maskCard A1 ≥ 2 := no_singletons hF.1 A1 hA1F
    have hlt1 : maskCard A1 < maskCard A2 := maskCard_lt_of_strictSubset h12
    have hlt2 : maskCard A2 < maskCard A3 := maskCard_lt_of_strictSubset h23
    have hle3 := maskCard_le_of_subset hA3T
    omega
  have hg_len : g = (avoidPair F x y).length := by
    unfold g layerG avoidPair
    rw [List.length_map]
    congr 1
    apply List.filter_congr; intro A hA
    simp only [Bool.beq_eq_decide_eq]
    have heq_iff : (A &&& P) = 0 ↔ (!memBit x A && !memBit y A) = true := by
      constructor
      · intro hAP0
        have hAx : memBit x A = false := by
          have h1 := congrArg (memBit x) hAP0; rw [memBit_and, memBit_zero, hxP, Bool.and_true] at h1; exact h1
        have hAy : memBit y A = false := by
          have h1 := congrArg (memBit y) hAP0; rw [memBit_and, memBit_zero, hyP, Bool.and_true] at h1; exact h1
        simp [hAx, hAy]
      · intro hxy0
        have hAT0 : subsetMask A T = true := subsetMask_iff.mpr fun z hz =>
          subsetMask_iff.mp (subset_unionAll (List.mem_filter.mpr ⟨hA, hxy0⟩)) z hz
        apply mask_ext.mp; intro z; rw [memBit_and, memBit_zero]
        cases hzA : memBit z A with
        | false => simp
        | true =>
          have hzT := subsetMask_iff.mp hAT0 z hzA
          have h0 := congrArg (memBit z) hTP_disj; rw [memBit_and, hzT, memBit_zero, Bool.true_and] at h0
          rw [h0]; rfl
    exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_iff] using heq_iff)
  have hdich := thm_pair_dichotomy hF hlen hle hxK hyK hne
  have hg_ge_n : g ≥ maskCard U := by
    rcases hdich with hfull | ⟨_, hgn⟩
    · exact False.elim (hnonfull hfull)
    · rw [hg_len]; exact hgn
  have hfreq_x : (layerG F T P).length + (layerH F T P x).length + freq F x = 2 * t := htr.1 x hxP
  have hT_Hx : T ∈ layerH F T P x := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hxP
  have hHx_pos : (layerH F T P x).length ≥ 1 := List.length_pos_of_mem hT_Hx
  have hfx' : freq F x = t := hfx
  have htg1 : t - g ≥ 1 := by dsimp only [g, P, T, U] at hfreq_x hHx_pos ⊢; omega
  have hG_nd : (layerG F T P).Nodup := by
    apply nodup_map_of_injOn (hnd.filter _)
    intro A1 h1 A2 h2 heq
    have h1' := List.mem_filter.mp h1; have h2' := List.mem_filter.mp h2
    have hA1P := beq_iff_eq.mp h1'.2; have hA2P := beq_iff_eq.mp h2'.2
    apply mask_ext.mp; intro z
    by_cases hzT : memBit z T = true
    · have := congrArg (memBit z) heq; rw [memBit_and, memBit_and, hzT, Bool.and_true, Bool.and_true] at this; exact this
    · have h1z := subsetMask_iff.mp (subset_unionAll h1'.1) z
      have h2z := subsetMask_iff.mp (subset_unionAll h2'.1) z
      have hzTf : memBit z T = false := Bool.eq_false_iff.mpr hzT
      cases hzA1 : memBit z A1 <;> cases hzA2 : memBit z A2 <;> try rfl
      · have hzP : memBit z P = true := by rw [memBit_sdiffMask]; exact (Bool.and_eq_true _ _).mpr ⟨h2z hzA2, by simp [hzTf]⟩
        have hb := congrArg (memBit z) hA2P; rw [memBit_and, hzA2, hzP, memBit_zero] at hb; cases hb
      · have hzP : memBit z P = true := by rw [memBit_sdiffMask]; exact (Bool.and_eq_true _ _).mpr ⟨h1z hzA1, by simp [hzTf]⟩
        have hb := congrArg (memBit z) hA1P; rw [memBit_and, hzA1, hzP, memBit_zero] at hb; cases hb
  have hH_nd : ∀ p, (layerH F T P p).Nodup := fun p => by
    apply nodup_map_of_injOn (hnd.filter _)
    intro A1 h1 A2 h2 heq
    have h1' := List.mem_filter.mp h1; have h2' := List.mem_filter.mp h2
    have hA1P := (beq_iff_eq.mp h1'.2).trans (beq_iff_eq.mp h2'.2).symm
    apply mask_ext.mp; intro z
    by_cases hzT : memBit z T = true
    · have := congrArg (memBit z) heq; rw [memBit_and, memBit_and, hzT, Bool.and_true, Bool.and_true] at this; exact this
    · have hzTf : memBit z T = false := Bool.eq_false_iff.mpr hzT
      have hb := congrArg (memBit z) hA1P; rw [memBit_and, memBit_and] at hb
      by_cases hzU : memBit z U = true
      · have hzP : memBit z P = true := by dsimp [P]; rw [memBit_sdiffMask]; simp [hzU, hzTf]
        simpa [hzP] using hb
      · have hzUf : memBit z U = false := Bool.eq_false_iff.mpr hzU
        have ha1f : memBit z A1 = false := by
          cases h : memBit z A1 with | false => rfl | true => rw [subsetMask_iff.mp (subset_unionAll h1'.1) z h] at hzUf; cases hzUf
        have ha2f : memBit z A2 = false := by
          cases h : memBit z A2 with | false => rfl | true => rw [subsetMask_iff.mp (subset_unionAll h2'.1) z h] at hzUf; cases hzUf
        rw [ha1f, ha2f]
  have hW_nd : (layerW F T P).Nodup := by
    apply nodup_map_of_injOn (hnd.filter _)
    intro A1 h1 A2 h2 heq
    have h1' := List.mem_filter.mp h1; have h2' := List.mem_filter.mp h2
    have hA1P := (beq_iff_eq.mp h1'.2).trans (beq_iff_eq.mp h2'.2).symm
    apply mask_ext.mp; intro z
    by_cases hzT : memBit z T = true
    · have := congrArg (memBit z) heq; rw [memBit_and, memBit_and, hzT, Bool.and_true, Bool.and_true] at this; exact this
    · have hzTf : memBit z T = false := Bool.eq_false_iff.mpr hzT
      have hb := congrArg (memBit z) hA1P; rw [memBit_and, memBit_and] at hb
      by_cases hzU : memBit z U = true
      · have hzP : memBit z P = true := by dsimp [P]; rw [memBit_sdiffMask]; simp [hzU, hzTf]
        simpa [hzP] using hb
      · have hzUf : memBit z U = false := Bool.eq_false_iff.mpr hzU
        have ha1f : memBit z A1 = false := by
          cases h : memBit z A1 with | false => rfl | true => rw [subsetMask_iff.mp (subset_unionAll h1'.1) z h] at hzUf; cases hzUf
        have ha2f : memBit z A2 = false := by
          cases h : memBit z A2 with | false => rfl | true => rw [subsetMask_iff.mp (subset_unionAll h2'.1) z h] at hzUf; cases hzUf
        rw [ha1f, ha2f]
  exact ⟨hk3, hr4, hn_eq, hg_len, hg_ge_n, htg1, hG_nd, hH_nd, hW_nd, hxP, hyP, hTU, hTP_disj, hTP_or⟩

/-! ## Lemma 1.1 (N21c): Any Nonfull Critical Pair Forces |K| >= 4 -/

theorem lem_p1_n21c_k_ge_4 {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x1 x2 : Nat} (hx1 : memBit x1 (critMask F t) = true) (hx2 : memBit x2 (critMask F t) = true)
    (hne : x1 ≠ x2)
    (hnonfull : topAvoidPair F x1 x2 ≠ sdiffMask (unionAll F) ((1 <<< x1) ||| (1 <<< x2))) :
    maskCard (critMask F t) ≥ 4 := by
  let U := unionAll F
  let K := critMask F t
  let T := topAvoidPair F x1 x2
  let P := sdiffMask U T
  have hdim := nonfull_dims hF hlen hle hx1 hx2 hne hnonfull
  have hk3 : maskCard P ≥ 3 := hdim.1
  have hx1P : memBit x1 P = true := hdim.2.2.2.2.2.2.2.2.2.1
  have hx2P : memBit x2 P = true := hdim.2.2.2.2.2.2.2.2.2.2.1
  have hrho := lem_rho_c_ge_3 hF hlen hle
  exact Classical.byContradiction fun hlt4 => by
    have hk_le3 : maskCard K ≤ 3 := by change ¬ (maskCard K ≥ 4) at hlt4; omega
    have hK_le1 : ∀ J, JoinIrreducible F J → maskCard (J &&& K) ≤ 1 := fun J hJ =>
      Classical.byContradiction fun hge2 => by
        have hdiff_le1 : maskCard (sdiffMask K (J &&& K)) ≤ 1 := by
          have hs := maskCard_sdiff (subsetMask_and_right J K); omega
        by_cases hcov0 : sdiffMask K (J &&& K) = 0
        · apply hrho.1 J hJ
          rw [subsetMask_iff]; intro z hzK
          cases hzJ : memBit z J with
          | true => rfl
          | false =>
            have hbit : memBit z (sdiffMask K (J &&& K)) = true := by
              dsimp only [K]; rw [memBit_sdiffMask, memBit_and]; simp [hzK, hzJ]
            rw [hcov0, memBit_zero] at hbit; cases hbit
        · obtain ⟨z, hz_mem⟩ := List.exists_mem_of_ne_nil (l := maskElems (sdiffMask K (J &&& K))) (by
            intro hem; have := maskCard_pos_iff.mpr hcov0; unfold maskCard at this; rw [hem, List.length_nil] at this; omega)
          have hz_diff : memBit z (sdiffMask K (J &&& K)) = true := mem_maskElems.mp hz_mem
          have hzK : memBit z K = true := by rw [memBit_sdiffMask] at hz_diff; exact (Bool.and_eq_true _ _).mp hz_diff |>.1
          have hall_z : ∀ w, memBit w (sdiffMask K (J &&& K)) = true → w = z := fun w hw => by
            apply Classical.byContradiction fun hne_wz => by
              have hsub2 : subsetMask ((1 <<< w) ||| (1 <<< z)) (sdiffMask K (J &&& K)) = true := by
                rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
                exact ⟨fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; exact hw,
                       fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; exact hz_diff⟩
              have hle2 := maskCard_le_of_subset hsub2
              have hd0 : ((1 <<< w) &&& (1 <<< z)) = 0 := by
                apply mask_ext.mp; intro u; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
                by_cases hu : u = w <;> simp [hu, hne_wz]
              rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hle2
              omega
          have hfz_pos : freq F z ≥ 1 := by
            have hfz := (memBit_critMask_iff F t z).mp hzK |>.2
            have ht9 := lem_min5_t_ge_9 hF hlen; omega
          have hFz_ne : F.filter (fun A => memBit z A) ≠ [] := by
            intro hem; unfold freq at hfz_pos; rw [hem, List.length_nil] at hfz_pos; omega
          obtain ⟨Az, hAz⟩ := List.exists_mem_of_ne_nil (l := F.filter (fun A => memBit z A)) hFz_ne
          have hAz' := List.mem_filter.mp hAz
          have hdecomp := lem_ji_decomp (maskCard U) Az hAz'.1 (maskCard_le_of_subset (subset_unionAll hAz'.1))
          have hz_any : ∃ J2, JoinIrreducible F J2 ∧ memBit z J2 = true := by
            have hbit := hAz'.2
            rw [hdecomp] at hbit
            rw [memBit_unionAll, List.any_eq_true] at hbit
            rcases hbit with ⟨J2, hJ2, hzJ2⟩
            have hJ2' := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ2).2
            exact ⟨J2, (isJI_iff F J2).mp hJ2'.1, hzJ2⟩
          rcases hz_any with ⟨J2, hJ2, hzJ2⟩
          apply hrho.2 J J2 hJ hJ2
          intro w hwK
          by_cases hwJ : memBit w J = true
          · exact Or.inl hwJ
          · right
            have hwd : memBit w (sdiffMask K (J &&& K)) = true := by
              rw [memBit_sdiffMask, memBit_and, hwK]; simp [hwJ]
            rw [hall_z w hwd]; exact hzJ2
    have htr_norm := lem_P_coatoms_and_trace_normal hF hlen hle hx1 hx2 hne hnonfull
    have ht9 := lem_min5_t_ge_9 hF hlen
    have hx1_pos : freq F x1 ≥ 1 := by
      have := (memBit_critMask_iff F t x1).mp hx1 |>.2; omega
    have hnoP : ∀ q, memBit q P = true → q ≠ x1 → q ≠ x2 → memBit q K = true → False := by
      intro q hqP hqx1 hqx2 hqK
      have hFx1_ne : F.filter (fun A => memBit x1 A) ≠ [] := by
        intro hem; unfold freq at hx1_pos; rw [hem, List.length_nil] at hx1_pos; omega
      obtain ⟨A1, hA1⟩ := List.exists_mem_of_ne_nil (l := F.filter (fun A => memBit x1 A)) hFx1_ne
      have hA1' := List.mem_filter.mp hA1
      have hdecomp := lem_ji_decomp (maskCard U) A1 hA1'.1 (maskCard_le_of_subset (subset_unionAll hA1'.1))
      have hmemJ : ∃ J, JoinIrreducible F J ∧ memBit x1 J = true := by
        have hb2 := hA1'.2
        rw [hdecomp, memBit_unionAll, List.any_eq_true] at hb2
        rcases hb2 with ⟨J, hJ, hx1J⟩
        have hJ' := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2
        exact ⟨J, (isJI_iff F J).mp hJ'.1, hx1J⟩
      rcases hmemJ with ⟨J, hJ, hx1J⟩
      have hJK := hK_le1 J hJ
      have hx2J : memBit x2 J = false := by
        cases hx2b : memBit x2 J with
        | false => rfl
        | true =>
          have hsub2 : subsetMask ((1 <<< x1) ||| (1 <<< x2)) (J &&& K) = true := by
            rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
            exact ⟨fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; dsimp only [K]; simp [memBit_and, hx1J, hx1],
                   fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; dsimp only [K]; simp [memBit_and, hx2b, hx2]⟩
          have hle2 := maskCard_le_of_subset hsub2
          have hd0 : ((1 <<< x1) &&& (1 <<< x2)) = 0 := by
            apply mask_ext.mp; intro u; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
            by_cases hu : u = x1 <;> simp [hu, hne]
          rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hle2; omega
      have hqJ : memBit q J = false := by
        cases hqb : memBit q J with
        | false => rfl
        | true =>
          have hsub2 : subsetMask ((1 <<< x1) ||| (1 <<< q)) (J &&& K) = true := by
            rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
            exact ⟨fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; dsimp only [K]; simp [memBit_and, hx1J, hx1],
                   fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; simp [memBit_and, hqb, hqK]⟩
          have hle2 := maskCard_le_of_subset hsub2
          have hd0 : ((1 <<< x1) &&& (1 <<< q)) = 0 := by
            apply mask_ext.mp; intro u; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
            by_cases hu : u = x1 <;> simp [hu, hqx1.symm]
          rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hle2; omega
      rcases htr_norm.2 J hJ.1 with h0' | ⟨p, _, hpEq⟩ | hP'
      · have h1 := congrArg (memBit x1) h0'; rw [memBit_and, hx1J, hx1P, memBit_zero] at h1; cases h1
      · have h1 := congrArg (memBit x2) hpEq
        have h2 := congrArg (memBit q) hpEq
        rw [memBit_and, hx2J, hx2P, memBit_sdiffMask, memBit_one_shiftLeft, hx2P] at h1
        rw [memBit_and, hqJ, hqP, memBit_sdiffMask, memBit_one_shiftLeft, hqP] at h2
        simp only [Bool.false_and, Bool.true_and] at h1 h2
        have hx2p : x2 = p := by cases hx2p' : (x2 == p) <;> simp [hx2p'] at h1; exact beq_iff_eq.mp hx2p'
        have hqp : q = p := by cases hqp' : (q == p) <;> simp [hqp'] at h2; exact beq_iff_eq.mp hqp'
        exact hqx2 (hqp.trans hx2p.symm)
      · have h1 := congrArg (memBit x2) hP'; rw [memBit_and, hx2J, hx2P] at h1; cases h1
    have hq_ex : ∃ q, memBit q P = true ∧ q ≠ x1 ∧ q ≠ x2 := by
      have hsub12 : subsetMask ((1 <<< x1) ||| (1 <<< x2)) P = true := by
        rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
        exact ⟨fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; exact hx1P,
               fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; exact hx2P⟩
      have hne_12P : ((1 <<< x1) ||| (1 <<< x2)) ≠ P := fun heq => by
        have hdisj : ((1 <<< x1) &&& (1 <<< x2)) = 0 := by
          apply mask_ext.mp; intro u; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
          by_cases hu : u = x1 <;> simp [hu, hne]
        rw [← heq, maskCard_or_disjoint hdisj, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hk3; omega
      obtain ⟨q, hq_mem⟩ := List.exists_mem_of_ne_nil (l := maskElems (sdiffMask P ((1 <<< x1) ||| (1 <<< x2)))) (by
        intro hem
        have hs0 : sdiffMask P ((1 <<< x1) ||| (1 <<< x2)) = 0 := by
          apply mask_ext.mp; intro u; rw [memBit_zero]
          cases hb : memBit u (sdiffMask P ((1 <<< x1) ||| (1 <<< x2))) with
          | false => rfl | true => have hm := mem_maskElems.mpr hb; rw [hem] at hm; cases hm
        have heq := subsetMask_antisymm hsub12 (subsetMask_iff.mpr fun u hu => by
          by_cases hu1 : memBit u ((1 <<< x1) ||| (1 <<< x2)) = true
          · exact hu1
          · have hb : memBit u (sdiffMask P ((1 <<< x1) ||| (1 <<< x2))) = true := by rw [memBit_sdiffMask]; simp [hu, hu1]
            rw [hs0, memBit_zero] at hb; cases hb)
        exact hne_12P heq)
      have hq := mem_maskElems.mp hq_mem
      rw [memBit_sdiffMask, memBit_or, memBit_one_shiftLeft, memBit_one_shiftLeft, Bool.and_eq_true] at hq
      exact ⟨q, hq.1, by intro h; subst h; simp at hq, by intro h; subst h; simp at hq⟩
    rcases hq_ex with ⟨q, hqP, hqx1, hqx2⟩
    have hq_notK : memBit q K = false := by
      cases hqb : memBit q K with | false => rfl | true => exact False.elim (hnoP q hqP hqx1 hqx2 hqb)
    have hq_U : memBit q U = true := by dsimp [P] at hqP; rw [memBit_sdiffMask] at hqP; exact (Bool.and_eq_true _ _).mp hqP |>.1
    have hfq_lt : freq F q ≤ t - 1 := by
      have hle_q := hle q
      have hnot_eq : freq F q ≠ t := fun heq => by
        have hk := (memBit_critMask_iff F t q).mpr ⟨hq_U, heq⟩; rw [hq_notK] at hk; cases hk
      omega
    have hsub_x1_q : ∀ A ∈ F.filter (fun A => memBit x1 A), A ∈ F.filter (fun A => memBit q A) := by
      intro A hA
      have hA' := List.mem_filter.mp hA
      have hdecomp := lem_ji_decomp (maskCard U) A hA'.1 (maskCard_le_of_subset (subset_unionAll hA'.1))
      have hmemJ : ∃ J, JoinIrreducible F J ∧ memBit x1 J = true ∧ subsetMask J A = true := by
        have hb2 := hA'.2
        rw [hdecomp, memBit_unionAll, List.any_eq_true] at hb2
        rcases hb2 with ⟨J, hJ, hx1J⟩
        have hJ' := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2
        exact ⟨J, (isJI_iff F J).mp hJ'.1, hx1J, hJ'.2⟩
      rcases hmemJ with ⟨J, hJ, hx1J, hJA⟩
      have hJK := hK_le1 J hJ
      have hx2J : memBit x2 J = false := by
        cases hx2b : memBit x2 J with
        | false => rfl
        | true =>
          have hsub2 : subsetMask ((1 <<< x1) ||| (1 <<< x2)) (J &&& K) = true := by
            rw [or_subsetMask_iff, subsetMask_iff, subsetMask_iff]
            exact ⟨fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; dsimp only [K]; simp [memBit_and, hx1J, hx1],
                   fun u hu => by rw [memBit_one_shiftLeft] at hu; simp at hu; subst hu; dsimp only [K]; simp [memBit_and, hx2b, hx2]⟩
          have hle2 := maskCard_le_of_subset hsub2
          have hd0 : ((1 <<< x1) &&& (1 <<< x2)) = 0 := by
            apply mask_ext.mp; intro u; rw [memBit_and, memBit_zero, memBit_one_shiftLeft, memBit_one_shiftLeft]
            by_cases hu : u = x1 <;> simp [hu, hne]
          rw [maskCard_or_disjoint hd0, maskCard_one_shiftLeft, maskCard_one_shiftLeft] at hle2; omega
      have hqJ : memBit q J = true := by
        rcases htr_norm.2 J hJ.1 with h0' | ⟨p, _, hpEq⟩ | hP'
        · have h1 := congrArg (memBit x1) h0'; rw [memBit_and, hx1J, hx1P, memBit_zero] at h1; cases h1
        · have h1 := congrArg (memBit x2) hpEq
          rw [memBit_and, hx2J, hx2P, memBit_sdiffMask, memBit_one_shiftLeft, hx2P] at h1
          simp only [Bool.false_and, Bool.true_and] at h1
          have hx2p : x2 = p := by cases hx2p' : (x2 == p) <;> simp [hx2p'] at h1; exact beq_iff_eq.mp hx2p'
          subst hx2p
          have h2 := congrArg (memBit q) hpEq
          rw [memBit_and, hqP, memBit_sdiffMask, memBit_one_shiftLeft, hqP, Bool.and_true] at h2
          simp [beq_false_of_ne hqx2] at h2; exact h2
        · have h1 := congrArg (memBit q) hP'; rw [memBit_and, hqP, Bool.and_true] at h1; exact h1
      exact List.mem_filter.mpr ⟨hA'.1, subsetMask_iff.mp hJA q hqJ⟩
    have hle_freq := nodup_length_le_of_subset (hF.1.1.1.filter _) hsub_x1_q
    have hfx1 := (memBit_critMask_iff F t x1).mp hx1 |>.2
    unfold freq at hfx1 hfq_lt; omega

theorem nodup_sum_map_le_of_subset_p1 {L1 L2 : List Nat} (hnd1 : L1.Nodup)
    (hsub : ∀ x ∈ L1, x ∈ L2) (f : Nat → Nat) :
    (L1.map f).sum ≤ (L2.map f).sum := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd1
    have hsp := sum_filter_add_not_p1 L2 (· == a) f
    have ha2 : a ∈ L2 := hsub a (by simp)
    have hfa_pos : (L2.filter (· == a)).length ≥ 1 := by
      have hmem : a ∈ L2.filter (· == a) := List.mem_filter.mpr ⟨ha2, by simp⟩
      exact List.length_pos_of_mem hmem
    have ha_le : f a ≤ ((L2.filter (· == a)).map f).sum := by
      cases hfa : L2.filter (· == a) with
      | nil => rw [hfa] at hfa_pos; simp at hfa_pos
      | cons b _ =>
        have hb : b = a := by
          have hb' : b ∈ L2.filter (· == a) := by rw [hfa]; simp
          exact beq_iff_eq.mp (List.mem_filter.mp hb').2
        simp only [List.map_cons, List.sum_cons, hb]; omega
    have ih' := @ih (L2.filter (fun x => !(x == a))) hnd'.2 (fun x hx => by
      refine List.mem_filter.mpr ⟨hsub x (by simp [hx]), ?_⟩
      simp [show x ≠ a from fun heq => hnd'.1 (heq ▸ hx)])
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## Lemma 1.2 (N32a): Global D_q^* = empty and w >= r + 1 -/

theorem lem_p1_n32a_coatoms_in_W {F : Family} (hF : MinimalCounterexample 5 F)
    {t : Nat} (hlen : F.length = 2 * t) (hle : ∀ w, freq F w ≤ t)
    {x y : Nat} (hxK : memBit x (critMask F t) = true) (hyK : memBit y (critMask F t) = true)
    (hne : x ≠ y)
    (hnonfull : topAvoidPair F x y ≠ sdiffMask (unionAll F) ((1 <<< x) ||| (1 <<< y))) :
    let U := unionAll F
    let T := topAvoidPair F x y
    let P := sdiffMask U T
    (∀ u, memBit u T = true → (maxAvoid F u &&& P) = P) ∧
    (layerW F T P).length ≥ maskCard T + 1 := by
  intro U T P
  have hnd := hF.1.1.1
  have hneF := hF.1.1.2.1
  have huc := hF.1.1.2.2.2
  have hdim := nonfull_dims hF hlen hle hxK hyK hne hnonfull
  have hk3 : maskCard P ≥ 3 := hdim.1
  have hr4 : maskCard T ≥ 4 := hdim.2.1
  have hn_eq : maskCard U = maskCard T + maskCard P := hdim.2.2.1
  have hg_len : (layerG F T P).length = (avoidPair F x y).length := hdim.2.2.2.1
  have hg_ge_n : (layerG F T P).length ≥ maskCard U := hdim.2.2.2.2.1
  have htg1 : t - (layerG F T P).length ≥ 1 := hdim.2.2.2.2.2.1
  have hG_nd : (layerG F T P).Nodup := hdim.2.2.2.2.2.2.1
  have hxP : memBit x P = true := hdim.2.2.2.2.2.2.2.2.2.1
  have hTU : subsetMask T U = true := hdim.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_disj : (T &&& P) = 0 := hdim.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTP_or : (T ||| P) = U := hdim.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htr := thm_three_trace_normal hF hlen hle hxK hyK hne hnonfull
  have hP_coat := (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).1
  have htraces := (lem_P_coatoms_and_trace_normal hF hlen hle hxK hyK hne hnonfull).2
  have hG_iff := htr.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_iff := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_G := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_W := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG_H3 := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht9 := lem_min5_t_ge_9 hF hlen
  have hfreq_lt_F : ∀ a, freq F a < F.length := fun a => by have := hle a; omega
  let K := critMask F t
  have hPK_in_Cu : ∀ u, memBit u T = true → ∀ q, memBit q (P &&& K) = true → memBit q (maxAvoid F u) = true := by
    intro u huT q hqPK
    rw [memBit_and] at hqPK
    have hqPK' := (Bool.and_eq_true _ _).mp hqPK
    have hqK := (memBit_critMask_iff F t q).mp hqPK'.2
    have huU := subsetMask_iff.mp hTU u huT
    have hne_qu : q ≠ u := fun heq => by
      subst heq; have h1 := congrArg (memBit q) hTP_disj
      rw [memBit_and, huT, hqPK'.1, memBit_zero] at h1; cases h1
    exact crit_mem_maxAvoid hF hle hlen hqK.1 huU hqK.2 hne_qu
  have hCu_P_or_H : ∀ u, memBit u T = true →
      (maxAvoid F u &&& P) = P ∨ ∃ q, memBit q (sdiffMask P K) = true ∧ (maxAvoid F u &&& P) = sdiffMask P (1 <<< q) := by
    intro u huT
    have hCu_F : maxAvoid F u ∈ F := maxAvoid_mem huc (hfreq_lt_F u)
    rcases htraces (maxAvoid F u) hCu_F with h0' | ⟨q, hqP, hqEq⟩ | hP'
    · exfalso
      have hx_in := hPK_in_Cu u huT x (by rw [memBit_and]; exact (Bool.and_eq_true _ _).mpr ⟨hxP, hxK⟩)
      have h1 := congrArg (memBit x) h0'; rw [memBit_and, hx_in, hxP, memBit_zero] at h1; cases h1
    · right
      have hq_notK : memBit q K = false := by
        cases hqb : memBit q K with
        | false => rfl
        | true =>
          have hq_in := hPK_in_Cu u huT q (by rw [memBit_and]; exact (Bool.and_eq_true _ _).mpr ⟨hqP, hqb⟩)
          have h1 := congrArg (memBit q) hqEq
          rw [memBit_and, hq_in, hqP, memBit_sdiffMask, memBit_one_shiftLeft] at h1; simp at h1
      exact ⟨q, by rw [memBit_sdiffMask]; simp [hq_notK]; exact hqP, hqEq⟩
    · exact Or.inl hP'
  let PnoK := sdiffMask P K
  let Dq : Nat → List Nat := fun q => (maskElems T).filter (fun v => (maxAvoid F v &&& P) == sdiffMask P (1 <<< q))
  let Qplus := (maskElems PnoK).filter (fun q => decide ((Dq q).length ≥ 1))
  have hQ_nd : Qplus.Nodup := (maskElems_nodup PnoK).filter _
  have hQ_P : ∀ q ∈ Qplus, memBit q P = true := fun q hq => by
    have h1 := mem_maskElems.mp (List.mem_filter.mp hq).1
    dsimp [PnoK] at h1; rw [memBit_sdiffMask] at h1; exact (Bool.and_eq_true _ _).mp h1 |>.1
  have hQ_notK : ∀ q ∈ Qplus, memBit q K = false := fun q hq => by
    have h1 := mem_maskElems.mp (List.mem_filter.mp hq).1
    dsimp [PnoK] at h1; rw [memBit_sdiffMask] at h1; simpa using (Bool.and_eq_true _ _).mp h1 |>.2
  have hDq_disj : ∀ q1 ∈ Qplus, ∀ q2 ∈ Qplus, q1 ≠ q2 → ∀ v ∈ maskElems T,
      v ∈ Dq q1 → v ∈ Dq q2 → False := by
    intro q1 hq1 q2 hq2 hne12 v _ hv1 hv2
    have h1 := beq_iff_eq.mp (List.mem_filter.mp hv1).2
    have h2 := beq_iff_eq.mp (List.mem_filter.mp hv2).2
    have heq := h1.symm.trans h2
    have hbit := congrArg (memBit q1) heq
    rw [@memBit_sdiffMask q1 P (1 <<< q1), @memBit_sdiffMask q1 P (1 <<< q2), memBit_one_shiftLeft, memBit_one_shiftLeft, hQ_P q1 hq1] at hbit
    simp [beq_false_of_ne hne12] at hbit
  have hw_lb : (layerW F T P).length + (Qplus.map (fun q => (Dq q).length)).sum ≥ 1 + maskCard T := by
    let Twin := (maskElems T).filter (fun u => (maxAvoid F u &&& P) == P)
    let cw : Family := T :: Twin.map (fun u => maxAvoid F u &&& T)
    have hcw_inW : ∀ A ∈ cw, A ∈ layerW F T P := by
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hA'
      · exact hT_W
      · rw [List.mem_map] at hA'; rcases hA' with ⟨u, hu, rfl⟩
        have hu' := List.mem_filter.mp hu
        have huP : (maxAvoid F u &&& P) = P := beq_iff_eq.mp hu'.2
        have hCu_sub : subsetMask (maxAvoid F u) U = true := subset_unionAll (maxAvoid_mem huc (hfreq_lt_F u))
        have h_or : ((maxAvoid F u &&& T) ||| P) = maxAvoid F u := by
          apply mask_ext.mp; intro z; rw [memBit_or, memBit_and]
          have hP_bit := congrArg (memBit z) huP; rw [memBit_and] at hP_bit
          have hU_bit := congrArg (memBit z) hTP_or; rw [memBit_or] at hU_bit
          cases h1 : memBit z (maxAvoid F u) <;> cases h2 : memBit z T <;> cases h3 : memBit z P
          all_goals try rfl
          all_goals try (exfalso; rw [h1, h3] at hP_bit; cases hP_bit)
          all_goals (exfalso; have := subsetMask_iff.mp hCu_sub z h1; rw [← hU_bit, h2, h3] at this; cases this)
        rw [hW_iff]
        exact ⟨subsetMask_and_right _ _, by rw [h_or]; exact maxAvoid_mem huc (hfreq_lt_F u)⟩
    have hcw_nd : cw.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_of_injOn ((maskElems_nodup T).filter _) (fun u1 h1 u2 h2 heq => by
        have h1' := List.mem_filter.mp h1; have h2' := List.mem_filter.mp h2
        have hu1T := mem_maskElems.mp h1'.1; have hu2T := mem_maskElems.mp h2'.1
        apply Classical.byContradiction fun hne12 => by
          have hP1 := beq_iff_eq.mp h1'.2; have hP2 := beq_iff_eq.mp h2'.2
          have hCu12 : maxAvoid F u1 = maxAvoid F u2 := by
            apply mask_ext.mp; intro z
            by_cases hzT : memBit z T = true
            · have hb := congrArg (memBit z) heq; rw [memBit_and, memBit_and, hzT, Bool.and_true, Bool.and_true] at hb; exact hb
            · have hzTf : memBit z T = false := Bool.eq_false_iff.mpr hzT
              have hsub1 := subsetMask_iff.mp (subset_unionAll (maxAvoid_mem huc (hfreq_lt_F u1))) z
              have hsub2 := subsetMask_iff.mp (subset_unionAll (maxAvoid_mem huc (hfreq_lt_F u2))) z
              have hU_bit := congrArg (memBit z) hTP_or; rw [memBit_or, hzTf, Bool.false_or] at hU_bit
              cases hzP : memBit z P with
              | true =>
                have h1p := congrArg (memBit z) hP1; have h2p := congrArg (memBit z) hP2
                rw [memBit_and, hzP, Bool.and_true] at h1p h2p; rw [h1p, h2p]
              | false =>
                have hzUf : memBit z U = false := hU_bit.symm.trans hzP
                have ha1 : memBit z (maxAvoid F u1) = false := by
                  cases h : memBit z (maxAvoid F u1) with | false => rfl | true => rw [hsub1 h] at hzUf; cases hzUf
                have ha2 : memBit z (maxAvoid F u2) = false := by
                  cases h : memBit z (maxAvoid F u2) with | false => rfl | true => rw [hsub2 h] at hzUf; cases hzUf
                rw [ha1, ha2]
          exact maxAvoid_ne_of_ne hF (subsetMask_iff.mp hTU u1 hu1T) (subsetMask_iff.mp hTU u2 hu2T) hne12 hCu12)⟩
      intro hin; rw [List.mem_map] at hin; rcases hin with ⟨u, hu, heq⟩
      have huT := mem_maskElems.mp (List.mem_filter.mp hu).1
      have hbit := congrArg (memBit u) heq
      rw [memBit_and, maxAvoid_avoid, huT] at hbit; cases hbit
    have hcw_le := nodup_length_le_of_subset hcw_nd hcw_inW
    have hsum_dq_eq : (Qplus.map (fun q => (Dq q).length)).sum =
        ((maskElems T).filter (fun u => !((maxAvoid F u &&& P) == P))).length := by
      let remT := (maskElems T).filter (fun u => !((maxAvoid F u &&& P) == P))
      have hrem_nd : remT.Nodup := (maskElems_nodup T).filter _
      have h_dq_sub : ∀ q ∈ Qplus, (Dq q).length = (remT.filter (fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q))).length := by
        intro q hq
        congr 1; unfold remT Dq; rw [List.filter_filter]; apply List.filter_congr; intro u _
        cases hP_eq : ((maxAvoid F u &&& P) == P) with
        | false => simp
        | true =>
          by_cases hbad : (maxAvoid F u &&& P) = sdiffMask P (1 <<< q)
          · exfalso
            have heq := (beq_iff_eq.mp hP_eq).symm.trans hbad
            have hbit := congrArg (memBit q) heq
            rw [hQ_P q hq, @memBit_sdiffMask q P (1 <<< q), memBit_one_shiftLeft] at hbit; simp at hbit
          · simp [hbad]
      have hcov : ∀ u ∈ remT, ∃ q ∈ Qplus, (maxAvoid F u &&& P) == sdiffMask P (1 <<< q) := by
        intro u hu
        have hu' := List.mem_filter.mp hu
        have huT := mem_maskElems.mp hu'.1
        rcases hCu_P_or_H u huT with hP | ⟨q, hqPnoK, hqEq⟩
        · have h1 := beq_iff_eq.mpr hP; rw [h1] at hu'; simp at hu'
        · have hu_dq : u ∈ Dq q := List.mem_filter.mpr ⟨hu'.1, beq_iff_eq.mpr hqEq⟩
          have hqQ : q ∈ Qplus := List.mem_filter.mpr ⟨mem_maskElems.mpr hqPnoK, decide_eq_true (List.length_pos_of_mem hu_dq)⟩
          exact ⟨q, hqQ, beq_iff_eq.mpr hqEq⟩
      -- Sum of disjoint filters equals remT.length!
      have h_exact : ∀ ls : List Nat, ls.Nodup → (∀ q ∈ ls, q ∈ Qplus) →
          ∀ us : List Nat, us.Nodup → (∀ u ∈ us, u ∈ remT) →
          (∀ u ∈ us, ∃ q ∈ ls, (maxAvoid F u &&& P) == sdiffMask P (1 <<< q)) →
          (ls.map (fun q => (us.filter (fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q))).length)).sum = us.length := by
        intro ls hls_nd hls_Q
        induction ls with
        | nil =>
          intro us _ _ hus_cov
          cases us with
          | nil => simp
          | cons u _ => obtain ⟨q, hq, _⟩ := hus_cov u (by simp); cases hq
        | cons q kt ih =>
          intro us hus_nd hus_rem hus_cov
          have hls' := List.nodup_cons.mp hls_nd
          have hqQ := hls_Q q (by simp)
          let predq : Nat → Bool := fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q)
          have hsp := length_filter_add_not us predq
          have hrest_cov : ∀ u ∈ us.filter (fun u => !predq u),
              ∃ q' ∈ kt, (maxAvoid F u &&& P) == sdiffMask P (1 <<< q') := fun u hu => by
            have hu' := List.mem_filter.mp hu
            obtain ⟨q', hq', hq'eq⟩ := hus_cov u hu'.1
            rcases List.mem_cons.mp hq' with rfl | hqkt
            · dsimp [predq] at hu'; rw [hq'eq] at hu'; simp at hu'
            · exact ⟨q', hqkt, hq'eq⟩
          have hkt_disj : ∀ q' ∈ kt, (us.filter (fun u => !predq u)).filter (fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q')) =
              us.filter (fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q')) := fun q' hq' => by
            rw [List.filter_filter]; apply List.filter_congr; intro u hu
            cases hq'_eq : ((maxAvoid F u &&& P) == sdiffMask P (1 <<< q')) with
            | false => simp
            | true =>
              simp only [Bool.true_and]
              have hq'Q := hls_Q q' (by simp [hq'])
              have hne_qq' : q ≠ q' := fun heq => hls'.1 (heq ▸ hq')
              cases hpq : predq u with
              | false => rfl
              | true =>
                exfalso
                have huT := (List.mem_filter.mp (hus_rem u hu)).1
                exact hDq_disj q hqQ q' hq'Q hne_qq' u huT (List.mem_filter.mpr ⟨huT, hpq⟩) (List.mem_filter.mpr ⟨huT, hq'_eq⟩)
          have hrec := ih hls'.2 (fun r hr => hls_Q r (by simp [hr])) (us.filter (fun u => !predq u)) (hus_nd.filter _)
            (fun u hu => hus_rem u (List.mem_filter.mp hu).1) hrest_cov
          have hmap_eq : kt.map (fun q' => (us.filter (fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q'))).length) =
              kt.map (fun q' => ((us.filter (fun u => !predq u)).filter (fun u => (maxAvoid F u &&& P) == sdiffMask P (1 <<< q'))).length) :=
            List.map_congr_left fun q' hq' => by rw [hkt_disj q' hq']
          simp only [List.map_cons, List.sum_cons]
          rw [hmap_eq, hrec]
          dsimp [predq] at hsp; exact hsp
      have h1 := h_exact Qplus hQ_nd (fun _ h => h) remT hrem_nd (fun _ h => h) hcov
      have hm := List.map_congr_left h_dq_sub
      rw [hm, h1]
    have hspT := length_filter_add_not (maskElems T) (fun u => (maxAvoid F u &&& P) == P)
    simp only [cw, List.length_cons, List.length_map] at hcw_le
    dsimp [Twin, maskCard] at hcw_le hsum_dq_eq hspT ⊢
    omega
  by_cases hs0 : Qplus.length = 0
  · have hQ_nil : Qplus = [] := List.eq_nil_of_length_eq_zero hs0
    have hallP : ∀ u, memBit u T = true → (maxAvoid F u &&& P) = P := by
      intro u huT
      rcases hCu_P_or_H u huT with hP | ⟨q, hqPnoK, hqEq⟩
      · exact hP
      · exfalso
        have hu_dq : u ∈ Dq q := List.mem_filter.mpr ⟨mem_maskElems.mpr huT, beq_iff_eq.mpr hqEq⟩
        have hqQ : q ∈ Qplus := List.mem_filter.mpr ⟨mem_maskElems.mpr hqPnoK, decide_eq_true (List.length_pos_of_mem hu_dq)⟩
        rw [hQ_nil] at hqQ; cases hqQ
    have hsum0 : (Qplus.map (fun q => (Dq q).length)).sum = 0 := by rw [hQ_nil]; simp
    exact ⟨hallP, by omega⟩
  · exfalso
    have hs1 : Qplus.length ≥ 1 := by omega
    have hq_delta_lb : ∀ q ∈ Qplus, t - freq F q ≥ ((layerG F T P).length - maskCard T) + (Dq q).length + 1 := by
      intro q hq
      have hqP := hQ_P q hq
      have hq_notK := hQ_notK q hq
      have hDq_ne : Dq q ≠ [] := by
        have hlen1 : (Dq q).length ≥ 1 := decide_eq_true_iff.mp (List.mem_filter.mp hq).2
        intro hem; rw [hem, List.length_nil] at hlen1; omega
      obtain ⟨vstar, hvstar_dq, hvstar_min⟩ := list_min_elem_nat (Dq q) hDq_ne (fun v => maskCard (maxAvoid F v))
      have hvstar_T : memBit vstar T = true := mem_maskElems.mp (List.mem_filter.mp hvstar_dq).1
      have hvstar_U : memBit vstar U = true := subsetMask_iff.mp hTU vstar hvstar_T
      have hvstar_Eq : (maxAvoid F vstar &&& P) = sdiffMask P (1 <<< q) := beq_iff_eq.mp (List.mem_filter.mp hvstar_dq).2
      have hqv_avoid : memBit q (maxAvoid F vstar) = false := by
        have h1 := congrArg (memBit q) hvstar_Eq
        rw [memBit_and, hqP, Bool.and_true, memBit_sdiffMask, memBit_one_shiftLeft] at h1
        simp at h1; exact h1
      have hvstar_notK : memBit vstar K = false := by
        cases hvb : memBit vstar K with
        | false => rfl
        | true =>
          have hCv : maxAvoid F vstar = sdiffMask U (1 <<< vstar) := thm_critical_coatom hF hlen hle hvb
          have hqv : memBit q (maxAvoid F vstar) = true := by
            rw [hCv, @memBit_sdiffMask q U (1 <<< vstar), memBit_one_shiftLeft]
            have hqU : memBit q U = true := by dsimp [P] at hqP; rw [memBit_sdiffMask] at hqP; exact (Bool.and_eq_true _ _).mp hqP |>.1
            have hne_qv : q ≠ vstar := fun heq => by
              subst heq; have h0 := congrArg (memBit q) hTP_disj
              rw [memBit_and, hvstar_T, hqP, memBit_zero] at h0; cases h0
            simp [hqU, hne_qv]
          rw [hqv] at hqv_avoid; cases hqv_avoid
      have hfv_lt : freq F vstar ≤ t - 1 := by
        have hle_v := hle vstar
        have hne_t : freq F vstar ≠ t := fun heq => by
          have hk := (memBit_critMask_iff F t vstar).mpr ⟨hvstar_U, heq⟩; rw [hvstar_notK] at hk; cases hk
        omega
      -- Part 1: Every A ∈ F with q ∈ A has vstar ∈ A
      let L_q := F.filter (fun A => memBit q A)
      have hLq_sub_v : ∀ A ∈ L_q, A ∈ F.filter (fun A => memBit vstar A) := fun A hA => by
        have hA' := List.mem_filter.mp hA
        refine List.mem_filter.mpr ⟨hA'.1, ?_⟩
        exact Classical.byContradiction fun hnv => by
          have hnvf : memBit vstar A = false := Bool.eq_false_iff.mpr hnv
          have hsubC := subset_maxAvoid hA'.1 hnvf
          have hqC := memBit_of_subsetMask hsubC hA'.2
          rw [hqv_avoid] at hqC; cases hqC
      -- Part 2: In widehat H_q, C_q and {C_u : u ∈ Dq q \ {vstar}} contain vstar
      let Hq_wits := (sdiffMask U (1 <<< q)) :: ((Dq q).filter (· != vstar)).map (maxAvoid F)
      have hHq_sub_v : ∀ A ∈ Hq_wits, A ∈ F.filter (fun A => memBit vstar A) := fun A hA => by
        rcases List.mem_cons.mp hA with rfl | hA'
        · have hCq_mem : sdiffMask U (1 <<< q) ∈ F := by
            rw [← hP_coat q hqP]; exact maxAvoid_mem huc (hfreq_lt_F q)
          have hvCq : memBit vstar (sdiffMask U (1 <<< q)) = true := by
            rw [memBit_sdiffMask, memBit_one_shiftLeft]
            have hne_vq : vstar ≠ q := fun heq => by
              subst heq; have h0 := congrArg (memBit vstar) hTP_disj
              rw [memBit_and, hvstar_T, hqP, memBit_zero] at h0; cases h0
            simp [hvstar_U, hne_vq]
          exact List.mem_filter.mpr ⟨hCq_mem, hvCq⟩
        · rw [List.mem_map] at hA'; rcases hA' with ⟨u, hu, rfl⟩
          have hu' := List.mem_filter.mp hu
          have hu_ne : u ≠ vstar := by simpa using hu'.2
          have hu_T : memBit u T = true := mem_maskElems.mp (List.mem_filter.mp hu'.1).1
          have hu_U : memBit u U = true := subsetMask_iff.mp hTU u hu_T
          have hvCu : memBit vstar (maxAvoid F u) = true := Classical.byContradiction fun hnv => by
            have hnvf : memBit vstar (maxAvoid F u) = false := Bool.eq_false_iff.mpr hnv
            have hCu_mem : maxAvoid F u ∈ F := maxAvoid_mem huc (hfreq_lt_F u)
            have hsub := subset_maxAvoid hCu_mem hnvf
            have hcard_le := maskCard_le_of_subset hsub
            have hmin := hvstar_min u hu'.1
            have heq := eq_of_subset_of_maskCard_eq hsub (by omega)
            exact maxAvoid_ne_of_ne hF hu_U hvstar_U hu_ne heq
          exact List.mem_filter.mpr ⟨maxAvoid_mem huc (hfreq_lt_F u), hvCu⟩
      have hHq_nd : Hq_wits.Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, nodup_map_of_injOn (((maskElems_nodup T).filter _).filter _) (fun u1 h1 u2 h2 heq => by
          have h1T := mem_maskElems.mp (List.mem_filter.mp (List.mem_filter.mp h1).1).1
          have h2T := mem_maskElems.mp (List.mem_filter.mp (List.mem_filter.mp h2).1).1
          exact Classical.byContradiction fun hne12 =>
            maxAvoid_ne_of_ne hF (subsetMask_iff.mp hTU u1 h1T) (subsetMask_iff.mp hTU u2 h2T) hne12 heq)⟩
        intro hin; rw [List.mem_map] at hin; rcases hin with ⟨u, hu, heq⟩
        have huT := mem_maskElems.mp (List.mem_filter.mp (List.mem_filter.mp hu).1).1
        have huU : memBit u U = true := subsetMask_iff.mp hTU u huT
        have hbit := congrArg (memBit u) heq
        rw [maxAvoid_avoid, @memBit_sdiffMask u U (1 <<< q), memBit_one_shiftLeft] at hbit
        have hne_uq : u ≠ q := fun heq' => by
          subst heq'; have h0 := congrArg (memBit u) hTP_disj; rw [memBit_and, huT, hqP, memBit_zero] at h0; cases h0
        simp [huU, hne_uq] at hbit
      have hHq_len : Hq_wits.length = (Dq q).length := by
        simp only [Hq_wits, List.length_cons, List.length_map]
        have hsp := length_filter_add_not (Dq q) (· != vstar)
        have h1 : (Dq q).filter (fun v => !(v != vstar)) = [vstar] :=
          nodup_filter_eq_singleton_p1 ((maskElems_nodup T).filter _) hvstar_dq _ (fun y _ hy => by simpa using hy) (by simp)
        rw [h1, List.length_singleton] at hsp; omega
      -- Part 3: In layerG, at least g - r members contain vstar
      let G_in := (layerG F T P).filter (fun A => memBit vstar A)
      let G_out := (layerG F T P).filter (fun A => !memBit vstar A)
      have hGout_le : G_out.length ≤ maskCard T := by
        by_cases hem : G_out = []
        · rw [hem, List.length_nil]; omega
        · have hGout_uc : UnionClosed G_out := by
            intro A hA B hB
            have hA' := List.mem_filter.mp hA; have hB' := List.mem_filter.mp hB
            have hAB := htr.2.2.2.2.1 A hA'.1 B hB'.1
            refine List.mem_filter.mpr ⟨hAB, ?_⟩
            have h1 : memBit vstar A = false := by simpa using hA'.2
            have h2 : memBit vstar B = false := by simpa using hB'.2
            simp [memBit_or, h1, h2]
          have hGout_H2 : HeightAtMost G_out 2 := fun c hc hch => Classical.byContradiction fun hgt => by
            have hc_last : ∀ m ∈ c, strictSubsetMask m T = true := fun m hm => by
              have hm' := List.mem_filter.mp (hc m hm)
              have hmT := (hG_iff m).mp hm'.1 |>.1
              have hmv : memBit vstar m = false := by simpa using hm'.2
              exact strictSubsetMask_iff.mpr ⟨(fun heq => by rw [← heq, hmv] at hvstar_T; cases hvstar_T), hmT⟩
            have hch' : StrictChain (c ++ [T]) := by
              clear hgt
              induction hch with
              | nil => exact StrictChain.singleton T
              | singleton a => exact StrictChain.cons (hc_last _ (by simp)) (StrictChain.singleton T)
              | cons h12 _ ih => exact StrictChain.cons h12 (ih (fun m hm => hc m (List.mem_cons_of_mem _ hm)) (fun m hm => hc_last m (List.mem_cons_of_mem _ hm)))
            have hc_G : ∀ m ∈ c ++ [T], m ∈ layerG F T P := fun m hm => by
              rcases List.mem_append.mp hm with hm1 | hm2
              · exact (List.mem_filter.mp (hc m hm1)).1
              · simp at hm2; subst hm2; exact hT_G
            have hbad := hG_H3 _ hc_G hch'
            rw [List.length_append, List.length_singleton] at hbad; omega
          have hcnt := lem_h2_count (hG_nd.filter _) hem hGout_uc hGout_H2
          have hU_sub : subsetMask (unionAll G_out) (sdiffMask T (1 <<< vstar)) = true := by
            rw [unionAll_subset_iff]; intro A hA
            have hA' := List.mem_filter.mp hA
            have hAT := (hG_iff A).mp hA'.1 |>.1
            have hAv : memBit vstar A = false := by simpa using hA'.2
            rw [subsetMask_iff]; intro z hz
            rw [memBit_sdiffMask, memBit_one_shiftLeft]
            rw [Bool.and_eq_true]
            exact ⟨subsetMask_iff.mp hAT z hz, by simp [show z ≠ vstar from fun h => by subst h; rw [hAv] at hz; cases hz]⟩
          have hcard_Tv := maskCard_sdiff (subsetMask_iff.mpr fun z hz => by
            rw [memBit_one_shiftLeft] at hz; simp at hz; subst hz; exact hvstar_T)
          have hcard_le := maskCard_le_of_subset hU_sub
          rw [maskCard_one_shiftLeft] at hcard_Tv
          dsimp only [G_out] at hcnt hcard_le ⊢
          omega
      have hspG := length_filter_add_not (layerG F T P) (fun A => memBit vstar A)
      have hGin_ge : G_in.length + maskCard T ≥ (layerG F T P).length := by
        dsimp [G_in, G_out] at hspG hGout_le ⊢; omega
      -- Combine 3 pairwise disjoint subsets of F.filter (memBit vstar)
      have hHq_in_v : ∀ A ∈ Hq_wits, (A &&& P) = sdiffMask P (1 <<< q) := fun A hA => by
        rcases List.mem_cons.mp hA with rfl | hA'
        · apply mask_ext.mp; intro z
          rw [memBit_and, @memBit_sdiffMask z U (1 <<< q), @memBit_sdiffMask z P (1 <<< q), memBit_one_shiftLeft]
          have hzP_U : memBit z P = true → memBit z U = true := by
            dsimp [P]; rw [memBit_sdiffMask]; exact fun h => (Bool.and_eq_true _ _).mp h |>.1
          by_cases hzP : memBit z P = true <;> by_cases hzq : z = q <;> simp [hzP, hzq]
          exact hzP_U hzP
        · rw [List.mem_map] at hA'; rcases hA' with ⟨u, hu, rfl⟩
          exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hu).1).2
      have hdisj_all : (L_q ++ Hq_wits ++ G_in).Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hnd.filter _, hHq_nd, ?_⟩, hG_nd.filter _, ?_⟩
        · intro A hA B hB heq; subst heq
          have hAq : memBit q A = true := (List.mem_filter.mp hA).2
          have hB_P := hHq_in_v A hB
          have hbit := congrArg (memBit q) hB_P
          rw [memBit_and, hAq, hqP, @memBit_sdiffMask q P (1 <<< q), memBit_one_shiftLeft] at hbit; simp at hbit
        · intro A hA B hB heq; subst heq
          have hBP0 : (A &&& P) = 0 := by
            have hB' := (List.mem_filter.mp hB).1
            unfold layerG at hB'; rw [List.mem_map] at hB'; rcases hB' with ⟨A0, hA0, rfl⟩
            apply mask_ext.mp; intro z; rw [memBit_and, memBit_and, memBit_zero]
            have hTP := congrArg (memBit z) hTP_disj; rw [memBit_and, memBit_zero] at hTP
            cases ha0 : memBit z A0 <;> cases ht0 : memBit z T <;> cases hp0 : memBit z P
            all_goals try rfl
            all_goals (rw [ht0, hp0] at hTP; cases hTP)
          rcases List.mem_append.mp hA with hAq | hAH
          · have hqA := (List.mem_filter.mp hAq).2
            have hbit := congrArg (memBit q) hBP0; rw [memBit_and, hqA, hqP, memBit_zero] at hbit; cases hbit
          · have hAP := hHq_in_v A hAH
            have heq0 := hAP.symm.trans hBP0
            have hyP := hdim.2.2.2.2.2.2.2.2.2.2.1
            have hxP' : memBit x (sdiffMask P (1 <<< q)) = true ∨ memBit y (sdiffMask P (1 <<< q)) = true := by
              by_cases hxq : x = q
              · right; rw [memBit_sdiffMask, memBit_one_shiftLeft, Bool.and_eq_true]; exact ⟨hyP, by simp [show y ≠ q from fun h => hne (hxq.trans h.symm)]⟩
              · left; rw [memBit_sdiffMask, memBit_one_shiftLeft, Bool.and_eq_true]; exact ⟨hxP, by simp [hxq]⟩
            rcases hxP' with hx' | hy'
            · have h1 := congrArg (memBit x) heq0; rw [hx', memBit_zero] at h1; cases h1
            · have h1 := congrArg (memBit y) heq0; rw [hy', memBit_zero] at h1; cases h1
      have hsub_all : ∀ A ∈ L_q ++ Hq_wits ++ G_in, A ∈ F.filter (fun A => memBit vstar A) := fun A hA => by
        rcases List.mem_append.mp hA with h1 | hG
        · rcases List.mem_append.mp h1 with hL | hH
          · exact hLq_sub_v A hL
          · exact hHq_sub_v A hH
        · have hG' := List.mem_filter.mp hG
          exact List.mem_filter.mpr ⟨(hG_iff A).mp hG'.1 |>.2, hG'.2⟩
      have hlen_fv := nodup_length_le_of_subset hdisj_all hsub_all
      rw [List.length_append, List.length_append, hHq_len] at hlen_fv
      have hfq_len : freq F q = L_q.length := rfl
      have hfv_len : freq F vstar = (F.filter (fun A => memBit vstar A)).length := rfl
      omega
    -- Call `lemma_n32a_contradiction`
    let sdel_nat := ((maskElems P).map (fun p => t - freq F p)).sum
    let sdq_nat := (Qplus.map (fun q => (Dq q).length)).sum
    have hsdel_lb : sdel_nat ≥ Qplus.length * ((layerG F T P).length - maskCard T + 1) + sdq_nat := by
      have hsub_P : (Qplus.map (fun q => t - freq F q)).sum ≤ sdel_nat :=
        nodup_sum_map_le_of_subset_p1 hQ_nd (fun q hq => mem_maskElems.mpr (hQ_P q hq)) _
      have hQ_sum_lb : Qplus.length * ((layerG F T P).length - maskCard T + 1) + sdq_nat ≤
          (Qplus.map (fun q => t - freq F q)).sum := by
        have h1 := list_sum_nat_le Qplus
          (fun q => ((layerG F T P).length - maskCard T + 1) + (Dq q).length)
          (fun q => t - freq F q) (fun q hq => by have := hq_delta_lb q hq; omega)
        rw [list_sum_nat_add, list_sum_nat_const] at h1
        exact h1
      omega
    have hw_int := htr.2.2.1
    have hsum_cast : ((maskElems P).map (fun p => Int.ofNat t - Int.ofNat (freq F p))).sum = Int.ofNat sdel_nat := by
      rw [← list_sum_int_ofNat]
      congr 1; apply List.map_congr_left; intro p hp
      have hpP := mem_maskElems.mp hp
      have hp_le := hle p
      simp only [Int.ofNat_eq_natCast]; omega
    have hg_r_gt : (layerG F T P).length - maskCard T ≥ 1 := by omega
    have hsdel_int : Int.ofNat sdel_nat - (Int.ofNat Qplus.length * (Int.ofNat (layerG F T P).length - Int.ofNat (maskCard T) + 1) + Int.ofNat sdq_nat) ≥ 0 := by
      have hnat_mul : Int.ofNat (Qplus.length * ((layerG F T P).length - maskCard T + 1)) =
          Int.ofNat Qplus.length * (Int.ofNat (layerG F T P).length - Int.ofNat (maskCard T) + 1) := by
        have h_sub : ((layerG F T P).length - maskCard T + 1) = (layerG F T P).length - maskCard T + 1 := rfl
        have hle_r : maskCard T ≤ (layerG F T P).length := by omega
        have hcast : Int.ofNat ((layerG F T P).length - maskCard T + 1) =
            Int.ofNat (layerG F T P).length - Int.ofNat (maskCard T) + 1 := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [← hcast]
        clear hw_int hsum_cast
        induction Qplus.length with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, int_ofNat_add_p1, ih]
          have hm : Int.ofNat (m + 1) = Int.ofNat m + 1 := by simp only [Int.ofNat_eq_natCast]; omega
          rw [hm]; grind
      simp only [Int.ofNat_eq_natCast] at hnat_mul hsdel_lb ⊢
      omega
    exact lemma_n32a_contradiction
      (Int.ofNat (maskCard P)) (Int.ofNat (maskCard T)) (Int.ofNat t)
      (Int.ofNat (layerG F T P).length) (Int.ofNat Qplus.length)
      (Int.ofNat (layerW F T P).length) (Int.ofNat sdq_nat) (Int.ofNat sdel_nat)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by
        have heq0 : (Int.ofNat (layerW F T P).length) = (Int.ofNat (maskCard P) - 1) * Int.ofNat (layerG F T P).length -
            (Int.ofNat (maskCard P) - 2) * Int.ofNat t - Int.ofNat sdel_nat := by
          rw [← hsum_cast]; exact hw_int
        omega)
      (by simp only [Int.ofNat_eq_natCast] at hw_lb ⊢; omega)
      hsdel_int
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)

end FranklHeight5