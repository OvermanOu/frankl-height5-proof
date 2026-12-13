import FranklHeight5.Basic

/- Pillar 1: Complete Nonfull Critical-Pair Extinction (Lemmas 1.2--1.4 / Theorem 3.5).
   All 11 single-source Farkas certificates matching `audit/standalone_height5_audit.py`,
   discharged in pure Lean 4 via `grind` (exact ring identity) + `Int.mul_nonneg` + `omega`. -/

namespace FranklHeight5

/-- Lemma 1.2 (N32a: D_q^* = empty => w >= r + 1), origin constant 3. -/
theorem lemma_n32a_contradiction
    (k r t g s w sdq sdel : Int)
    (hk : k ≥ 3) (hs : s ≥ 1)
    (heq_w : (k - 1) * g - (k - 2) * t - sdel - w = 0)
    (hin_w : w - (1 + r - sdq) ≥ 0)
    (hin_sdel : sdel - (s * (g - r + 1) + sdq) ≥ 0)
    (hin_tg : t - g - 1 ≥ 0)
    (hin_gr : g - r - 1 ≥ 0) : False := by
  have hid :
      1 * ((k - 1) * g - (k - 2) * t - sdel - w) +
      1 * (w - (1 + r - sdq)) +
      1 * (sdel - (s * (g - r + 1) + sdq)) +
      (k - 2) * (t - g - 1) +
      (s - 1) * (g - r - 1) = -(k + 2 * s - 2) := by grind
  have hm1 : (k - 2) * (t - g - 1) ≥ 0 := Int.mul_nonneg (by omega) hin_tg
  have hm2 : (s - 1) * (g - r - 1) ≥ 0 := Int.mul_nonneg (by omega) hin_gr
  omega

/-- Lemma 1.3(1) (s_ft: min-g nonfull pair satisfies all_FT), origin constant 2. -/
theorem prop_s_ft_contradiction
    (k r t g gpz s0 hpz sd w : Int)
    (hk : k ≥ 3) (hsd : sd ≥ 0)
    (heq_w : (k - 1) * g - (k - 2) * t - sd - w = 0)
    (hin_w : w - (r + 1) ≥ 0)
    (hin_s0 : r - s0 ≥ 0)
    (hin_hpz : t - g - 1 - hpz ≥ 0)
    (heq_gpz : s0 + hpz - gpz = 0)
    (hin_gpz : gpz - g ≥ 0)
    (hin_tg : t - 1 - g ≥ 0) : False := by
  have hid :
      1 * ((k - 1) * g - (k - 2) * t - sd - w) +
      1 * (w - (r + 1)) +
      1 * (r - s0) +
      1 * (t - g - 1 - hpz) +
      1 * (s0 + hpz - gpz) +
      1 * (gpz - g) +
      (k - 3) * (t - 1 - g) = -(sd + k - 1) := by grind
  have hm : (k - 3) * (t - 1 - g) ≥ 0 := Int.mul_nonneg (by omega) hin_tg
  omega

/-- Single-source constraint package for Lemma 1.3(2) (`s_m1`). -/
structure P1M1State where
  k : Int
  r : Int
  n : Int
  t : Int
  g : Int
  s0 : Int
  ss : Int
  bw0 : Int
  bws : Int
  ds : Int
  sd_rem : Int
  a0_0 : Int
  a0_1 : Int
  a0_rem : Int
  as_0 : Int
  as_1 : Int
  as_rem : Int
  x11_0 : Int
  x11_1 : Int
  x11_rem : Int
  h00_0 : Int
  h00_1 : Int
  h00_rem : Int
  b12 : Bool
  b21 : Bool
  hk : k ≥ 3
  hr : r ≥ 2
  htg : t - g ≥ 1
  hbw0 : bw0 ≥ 0
  hbws : bws ≥ 0
  hds : ds ≥ 0
  hsd_rem : sd_rem ≥ 0
  ha0_0 : a0_0 ≥ 0
  ha0_1 : a0_1 ≥ 0
  ha0_rem : a0_rem ≥ 0
  has_0 : as_0 ≥ 0
  has_1 : as_1 ≥ 0
  has_rem : as_rem ≥ 0
  hx11_0 : x11_0 ≥ 0
  hx11_1 : x11_1 ≥ 0
  hx11_rem : x11_rem ≥ 0
  hh00_0 : h00_0 ≥ 0
  hh00_1 : h00_1 ≥ 0
  hh00_rem : h00_rem ≥ 0
  hs0 : s0 ≥ 0
  hss : ss ≥ 0
  heq_n : n - (r + k) = 0
  heq_id0 : s0 + t - g - n - (a0_0 + a0_1 + a0_rem + bw0) = 0
  heq_ids : ss + t - g - n - (as_0 + as_1 + as_rem + bws + ds) = 0
  heq_h0 : a0_0 + as_0 - x11_0 + h00_0 - (t - g - 1) = 0
  heq_h1 : a0_1 + as_1 - x11_1 + h00_1 - (t - g - 1) = 0
  heq_hrem : a0_rem + as_rem - x11_rem + h00_rem - ((k - 2) * (t - g - 1) + sd_rem) = 0
  hin_h0_ub : r - 1 - h00_0 ≥ 0
  hin_h1_ub : r - 1 - h00_1 ≥ 0
  hb21_0 : b21 = true → as_0 - x11_0 + r - s0 - h00_0 ≥ 0
  hb21_1 : b21 = true → as_1 - x11_1 + r - s0 - h00_1 ≥ 0
  hb21_r : b21 = true → as_rem - x11_rem + (k - 2) * (r - s0) - h00_rem ≥ 0
  hb12_0 : b12 = true → a0_0 - x11_0 + r - ss - h00_0 ≥ 0
  hb12_1 : b12 = true → a0_1 - x11_1 + r - ss - h00_1 ≥ 0
  hb12_r : b12 = true → a0_rem - x11_rem + (k - 2) * (r - ss) - h00_rem ≥ 0
  heq_h00_s0 : b12 = false → b21 = false → s0 ≥ 2 → h00_0 = 0 ∧ h00_1 = 0
  hb21_not1 : b21 = true → b12 = false → 1 - ss ≥ 0
  hb12_not1 : b12 = true → b21 = false → 1 - s0 ≥ 0
  heq_mode : b12 = false → b21 = false → s0 - ss = 0 ∧ r - 1 - s0 ≥ 0

/-- Lemma 1.3(2) (`s_m1` UNSAT across all 5 branches, origin constants [6, 4, 6, 6, 12]). -/
theorem prop_s_m1_contradiction (S : P1M1State) : False := by
  have hk := S.hk
  have hr := S.hr
  have heq_n := S.heq_n
  have heq_id0 := S.heq_id0
  have heq_ids := S.heq_ids
  have heq_h0 := S.heq_h0
  have heq_h1 := S.heq_h1
  have heq_hrem := S.heq_hrem
  have hin_h0_ub := S.hin_h0_ub
  have hin_h1_ub := S.hin_h1_ub
  have hbw0 := S.hbw0
  have hbws := S.hbws
  have hds := S.hds
  have hsd_rem := S.hsd_rem
  have ha0_0 := S.ha0_0
  have ha0_1 := S.ha0_1
  have ha0_rem := S.ha0_rem
  have has_0 := S.has_0
  have has_1 := S.has_1
  have has_rem := S.has_rem
  have hx11_0 := S.hx11_0
  have hx11_1 := S.hx11_1
  have hx11_rem := S.hx11_rem
  cases hb12 : S.b12 <;> cases hb21 : S.b21
  · -- (0, 0) EQ branch
    obtain ⟨hs0_ss, hs0_r1⟩ := S.heq_mode hb12 hb21
    by_cases hs2 : S.s0 ≥ 2
    · obtain ⟨hh0, hh1⟩ := S.heq_h00_s0 hb12 hb21 hs2
      have hid :
          1 * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
          1 * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
          1 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
          1 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
          2 * (S.n - (S.r + S.k)) -
          1 * S.h00_0 - 1 * S.h00_1 + 1 * (S.s0 - S.ss) +
          2 * (S.r - 1 - S.s0) =
          -(S.a0_rem + S.as_rem + S.bw0 + S.bws + 2 * (S.k - 3) + S.ds + S.x11_0 + S.x11_1 + 6) := by grind
      omega
    · have hs0_1 : 1 - S.s0 ≥ 0 := by omega
      have hid :
          1 * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
          1 * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
          1 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
          1 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
          2 * (S.n - (S.r + S.k)) +
          1 * (S.s0 - S.ss) +
          2 * (1 - S.s0) + 1 * (S.r - 1 - S.h00_0) + 1 * (S.r - 1 - S.h00_1) =
          -(S.a0_rem + S.as_rem + S.bw0 + S.bws + 2 * (S.k - 3) + S.ds + S.x11_0 + S.x11_1 + 4) := by grind
      omega
  · -- (0, 1) branch
    have hin_b21_r := S.hb21_r hb21
    have hin_ss_1 := S.hb21_not1 hb21 hb12
    have hid :
        (S.k - 2) * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
        2 * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
        1 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
        1 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
        1 * (S.a0_rem + S.as_rem - S.x11_rem + S.h00_rem - ((S.k - 2) * (S.t - S.g - 1) + S.sd_rem)) +
        S.k * (S.n - (S.r + S.k)) +
        1 * (S.as_rem - S.x11_rem + (S.k - 2) * (S.r - S.s0) - S.h00_rem) +
        1 * (S.r - 1 - S.h00_0) + 1 * (S.r - 1 - S.h00_1) + 2 * (1 - S.ss) =
        -(S.a0_0 * (S.k - 3) + S.a0_1 * (S.k - 3) + S.a0_rem * (S.k - 3) +
          S.as_0 + S.as_1 + S.bw0 * (S.k - 3) + S.bw0 + 2 * S.bws +
          (S.k - 3) * (S.k - 3) + 5 * (S.k - 3) + 2 * S.ds + S.sd_rem +
          S.x11_0 + S.x11_1 + 2 * S.x11_rem + 6) := by grind
    have h01 : S.k - 2 ≥ 0 := by omega
    have hdk : S.k - 3 ≥ 0 := by omega
    have hlhs_nn :
        (S.k - 2) * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
        2 * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
        1 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
        1 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
        1 * (S.a0_rem + S.as_rem - S.x11_rem + S.h00_rem - ((S.k - 2) * (S.t - S.g - 1) + S.sd_rem)) +
        S.k * (S.n - (S.r + S.k)) +
        1 * (S.as_rem - S.x11_rem + (S.k - 2) * (S.r - S.s0) - S.h00_rem) +
        1 * (S.r - 1 - S.h00_0) + 1 * (S.r - 1 - S.h00_1) + 2 * (1 - S.ss) ≥ 0 := by
      have : (S.k - 2) * 0 = 0 := Int.mul_zero _
      have : S.k * 0 = 0 := Int.mul_zero _
      rw [heq_id0, heq_n]
      omega
    have hrhs_nn :
        S.a0_0 * (S.k - 3) + S.a0_1 * (S.k - 3) + S.a0_rem * (S.k - 3) +
        S.as_0 + S.as_1 + S.bw0 * (S.k - 3) + S.bw0 + 2 * S.bws +
        (S.k - 3) * (S.k - 3) + 5 * (S.k - 3) + 2 * S.ds + S.sd_rem +
        S.x11_0 + S.x11_1 + 2 * S.x11_rem + 6 ≥ 6 := by
      have p1 := Int.mul_nonneg ha0_0 hdk
      have p2 := Int.mul_nonneg ha0_1 hdk
      have p3 := Int.mul_nonneg ha0_rem hdk
      have p4 := Int.mul_nonneg hbw0 hdk
      have p5 := Int.mul_nonneg hdk hdk
      omega
    omega
  · -- (1, 0) branch
    have hin_b12_r := S.hb12_r hb12
    have hin_s0_1 := S.hb12_not1 hb12 hb21
    have hid :
        2 * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
        (S.k - 2) * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
        1 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
        1 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
        1 * (S.a0_rem + S.as_rem - S.x11_rem + S.h00_rem - ((S.k - 2) * (S.t - S.g - 1) + S.sd_rem)) +
        S.k * (S.n - (S.r + S.k)) +
        1 * (S.a0_rem - S.x11_rem + (S.k - 2) * (S.r - S.ss) - S.h00_rem) +
        1 * (S.r - 1 - S.h00_0) + 1 * (S.r - 1 - S.h00_1) + 2 * (1 - S.s0) =
        -(S.a0_0 + S.a0_1 + S.as_0 * (S.k - 3) + S.as_1 * (S.k - 3) + S.as_rem * (S.k - 3) +
          2 * S.bw0 + S.bws * (S.k - 3) + S.bws + (S.k - 3) * (S.k - 3) +
          (S.k - 3) * S.ds + 5 * (S.k - 3) + S.ds + S.sd_rem +
          S.x11_0 + S.x11_1 + 2 * S.x11_rem + 6) := by grind
    have hdk : S.k - 3 ≥ 0 := by omega
    have hlhs_nn :
        2 * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
        (S.k - 2) * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
        1 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
        1 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
        1 * (S.a0_rem + S.as_rem - S.x11_rem + S.h00_rem - ((S.k - 2) * (S.t - S.g - 1) + S.sd_rem)) +
        S.k * (S.n - (S.r + S.k)) +
        1 * (S.a0_rem - S.x11_rem + (S.k - 2) * (S.r - S.ss) - S.h00_rem) +
        1 * (S.r - 1 - S.h00_0) + 1 * (S.r - 1 - S.h00_1) + 2 * (1 - S.s0) ≥ 0 := by
      rw [heq_ids, heq_n]
      omega
    have hrhs_nn :
        S.a0_0 + S.a0_1 + S.as_0 * (S.k - 3) + S.as_1 * (S.k - 3) + S.as_rem * (S.k - 3) +
        2 * S.bw0 + S.bws * (S.k - 3) + S.bws + (S.k - 3) * (S.k - 3) +
        (S.k - 3) * S.ds + 5 * (S.k - 3) + S.ds + S.sd_rem +
        S.x11_0 + S.x11_1 + 2 * S.x11_rem + 6 ≥ 6 := by
      have p1 := Int.mul_nonneg has_0 hdk
      have p2 := Int.mul_nonneg has_1 hdk
      have p3 := Int.mul_nonneg has_rem hdk
      have p4 := Int.mul_nonneg hbws hdk
      have p5 := Int.mul_nonneg hdk hds
      have p6 := Int.mul_nonneg hdk hdk
      omega
    omega
  · -- (1, 1) branch
    have hb21_0 := S.hb21_0 hb21
    have hb21_1 := S.hb21_1 hb21
    have hb21_r := S.hb21_r hb21
    have hb12_0 := S.hb12_0 hb12
    have hb12_1 := S.hb12_1 hb12
    have hb12_r := S.hb12_r hb12
    have hid :
        S.k * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
        S.k * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
        2 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
        2 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
        2 * (S.a0_rem + S.as_rem - S.x11_rem + S.h00_rem - ((S.k - 2) * (S.t - S.g - 1) + S.sd_rem)) +
        (2 * S.k) * (S.n - (S.r + S.k)) +
        1 * (S.as_0 - S.x11_0 + S.r - S.s0 - S.h00_0) +
        1 * (S.as_1 - S.x11_1 + S.r - S.s0 - S.h00_1) +
        1 * (S.as_rem - S.x11_rem + (S.k - 2) * (S.r - S.s0) - S.h00_rem) +
        1 * (S.a0_0 - S.x11_0 + S.r - S.ss - S.h00_0) +
        1 * (S.a0_1 - S.x11_1 + S.r - S.ss - S.h00_1) +
        1 * (S.a0_rem - S.x11_rem + (S.k - 2) * (S.r - S.ss) - S.h00_rem) =
        -(S.a0_0 * (S.k - 3) + S.a0_1 * (S.k - 3) + S.a0_rem * (S.k - 3) +
          S.as_0 * (S.k - 3) + S.as_1 * (S.k - 3) + S.as_rem * (S.k - 3) +
          S.bw0 * (S.k - 3) + 3 * S.bw0 + S.bws * (S.k - 3) + 3 * S.bws +
          2 * (S.k - 3) * (S.k - 3) + (S.k - 3) * S.ds + 10 * (S.k - 3) +
          3 * S.ds + 2 * S.sd_rem + 4 * S.x11_0 + 4 * S.x11_1 + 4 * S.x11_rem + 12) := by grind
    have hdk : S.k - 3 ≥ 0 := by omega
    have hlhs_nn :
        S.k * (S.s0 + S.t - S.g - S.n - (S.a0_0 + S.a0_1 + S.a0_rem + S.bw0)) +
        S.k * (S.ss + S.t - S.g - S.n - (S.as_0 + S.as_1 + S.as_rem + S.bws + S.ds)) +
        2 * (S.a0_0 + S.as_0 - S.x11_0 + S.h00_0 - (S.t - S.g - 1)) +
        2 * (S.a0_1 + S.as_1 - S.x11_1 + S.h00_1 - (S.t - S.g - 1)) +
        2 * (S.a0_rem + S.as_rem - S.x11_rem + S.h00_rem - ((S.k - 2) * (S.t - S.g - 1) + S.sd_rem)) +
        (2 * S.k) * (S.n - (S.r + S.k)) +
        1 * (S.as_0 - S.x11_0 + S.r - S.s0 - S.h00_0) +
        1 * (S.as_1 - S.x11_1 + S.r - S.s0 - S.h00_1) +
        1 * (S.as_rem - S.x11_rem + (S.k - 2) * (S.r - S.s0) - S.h00_rem) +
        1 * (S.a0_0 - S.x11_0 + S.r - S.ss - S.h00_0) +
        1 * (S.a0_1 - S.x11_1 + S.r - S.ss - S.h00_1) +
        1 * (S.a0_rem - S.x11_rem + (S.k - 2) * (S.r - S.ss) - S.h00_rem) ≥ 0 := by
      rw [heq_id0, heq_ids, heq_n]
      omega
    have hrhs_nn :
        S.a0_0 * (S.k - 3) + S.a0_1 * (S.k - 3) + S.a0_rem * (S.k - 3) +
        S.as_0 * (S.k - 3) + S.as_1 * (S.k - 3) + S.as_rem * (S.k - 3) +
        S.bw0 * (S.k - 3) + 3 * S.bw0 + S.bws * (S.k - 3) + 3 * S.bws +
        2 * (S.k - 3) * (S.k - 3) + (S.k - 3) * S.ds + 10 * (S.k - 3) +
        3 * S.ds + 2 * S.sd_rem + 4 * S.x11_0 + 4 * S.x11_1 + 4 * S.x11_rem + 12 ≥ 12 := by
      have p1 := Int.mul_nonneg ha0_0 hdk
      have p2 := Int.mul_nonneg ha0_1 hdk
      have p3 := Int.mul_nonneg ha0_rem hdk
      have p4 := Int.mul_nonneg has_0 hdk
      have p5 := Int.mul_nonneg has_1 hdk
      have p6 := Int.mul_nonneg has_rem hdk
      have p7 := Int.mul_nonneg hbw0 hdk
      have p8 := Int.mul_nonneg hbws hdk
      have p9 := Int.mul_nonneg hdk hds
      have p10 : 2 * (S.k - 3) * (S.k - 3) ≥ 0 := by
        rw [Int.mul_assoc]
        exact Int.mul_nonneg (by omega) (Int.mul_nonneg hdk hdk)
      omega
    omega

/-- Single-source constraint package for Lemma 1.4 (`s_ind`). -/
structure P1IndState where
  k : Int
  r : Int
  L : Int
  n : Int
  t : Int
  g : Int
  d1 : Int
  d2 : Int
  A0 : Int
  M1 : Int
  s1 : Int
  s2 : Int
  bw1 : Int
  bw2 : Int
  sum_dp : Int
  err2 : Int
  sa1 : Int
  sa2 : Int
  sx11 : Int
  sh00 : Int
  b12 : Bool
  b21 : Bool
  hL : L ≥ 1
  hrL : r - (L + 1) ≥ 0
  htg : t - g ≥ 1
  hd1 : d1 ≥ 1
  hd2 : d2 ≥ 1
  hM1 : M1 ≥ 0
  hs1 : s1 ≥ 0
  hs2 : s2 ≥ 0
  hbw1 : bw1 ≥ 0
  hbw2 : bw2 ≥ 0
  hsum_dp : sum_dp ≥ 0
  herr2 : err2 ≥ 0
  hsa1 : sa1 ≥ 0
  hsa2 : sa2 ≥ 0
  hsx11 : sx11 ≥ 0
  hsh00 : sh00 ≥ 0
  hm1_ub : r - L - M1 ≥ 0
  herr_ub : L - err2 ≥ 0
  heq_n : n - (r + k) = 0
  heq_a0 : A0 - (s1 + t - g - n - 1) = 0
  heq_i1 : s1 + t - g - n - (sa1 + bw1 + d1) = 0
  heq_i2 : s2 + t - g - n + err2 - (sa2 + bw2 + d2) = 0
  heq_ih : sa1 + sa2 - sx11 + sh00 - (k * (t - g - 1) + sum_dp) = 0
  hb21 : b21 = true → sa2 - sx11 + k * (M1 - s1 + 1) - sh00 ≥ 0
  hb12 : b12 = true → sa1 - sx11 + k * (r - s2) - sh00 ≥ 0
  hdisj : b12 = true ∨ b21 = true →
    k * (r - L) - sh00 ≥ 0 ∨ k * (r + A0 + 1) - 2 * sh00 ≥ 0
  hs1_zero : s1 = 0 → b21 = false
  hb21_not1 : b21 = true → b12 = false → 1 - s2 ≥ 0
  hb12_not1 : b12 = true → b21 = false → 1 - s1 ≥ 0

/-- Lemma 1.4 (`s_ind` forces EQ `b12 = false ∧ b21 = false` whenever `k >= 4`,
    origin constants [28, 14, 60, 108]). -/
theorem thm_s_ind_forces_eq (S : P1IndState) (hk : S.k ≥ 4) :
    S.b12 = false ∧ S.b21 = false := by
  have hL := S.hL
  have hrL := S.hrL
  have hr2 : S.r ≥ 2 := by omega
  have hd1 := S.hd1
  have hd2 := S.hd2
  have hm1_ub := S.hm1_ub
  have herr_ub := S.herr_ub
  have heq_n := S.heq_n
  have heq_a0 := S.heq_a0
  have heq_i1 := S.heq_i1
  have heq_i2 := S.heq_i2
  have heq_ih := S.heq_ih
  have hbw1 := S.hbw1
  have hbw2 := S.hbw2
  have hsum_dp := S.hsum_dp
  have hsa1 := S.hsa1
  have hsa2 := S.hsa2
  have hsx11 := S.hsx11
  have hdk : S.k - 4 ≥ 0 := by omega
  have hdr : S.r - 2 ≥ 0 := by omega
  have hdL : S.L - 1 ≥ 0 := by omega
  cases hb12 : S.b12 <;> cases hb21 : S.b21
  · exact ⟨rfl, rfl⟩
  · -- (0, 1) branch, origin constant 14
    exfalso
    have hs1_ge1 : S.s1 ≥ 1 := by
      have h0 := S.hs1
      by_cases heq0 : S.s1 = 0
      · have hfalse := S.hs1_zero heq0
        rw [hb21] at hfalse
        cases hfalse
      · omega
    have hds1 : S.s1 - 1 ≥ 0 := by omega
    have hin_b21 := S.hb21 hb21
    have hin_s2 := S.hb21_not1 hb21 hb12
    have hid :
        (S.k - 2) * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
        2 * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
        1 * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
        S.k * (S.n - (S.r + S.k)) +
        1 * (S.sa2 - S.sx11 + S.k * (S.M1 - S.s1 + 1) - S.sh00) +
        S.k * (S.r - S.L - S.M1) +
        2 * (S.L - S.err2) + 2 * (1 - S.s2) +
        (S.k - 2) * (S.d1 - 1) + 2 * (S.d2 - 1) =
        -(S.bw1 * (S.k - 4) + 2 * S.bw1 + 2 * S.bw2 + (S.L - 1) * (S.k - 4) + 2 * (S.L - 1) +
          (S.k - 4) * (S.k - 4) + (S.k - 4) * S.sa1 + 8 * (S.k - 4) + 2 * (S.s1 - 1) +
          S.sa1 + S.sum_dp + 2 * S.sx11 + 14) := by grind
    have hkd1 := Int.mul_nonneg (by omega : S.k - 2 ≥ 0) (by omega : S.d1 - 1 ≥ 0)
    have hkrm := Int.mul_nonneg (by omega : S.k ≥ 0) hm1_ub
    have hlhs_nn :
        (S.k - 2) * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
        2 * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
        1 * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
        S.k * (S.n - (S.r + S.k)) +
        1 * (S.sa2 - S.sx11 + S.k * (S.M1 - S.s1 + 1) - S.sh00) +
        S.k * (S.r - S.L - S.M1) +
        2 * (S.L - S.err2) + 2 * (1 - S.s2) +
        (S.k - 2) * (S.d1 - 1) + 2 * (S.d2 - 1) ≥ 0 := by
      rw [heq_i1, heq_i2, heq_ih, heq_n]
      omega
    have hrhs_nn :
        S.bw1 * (S.k - 4) + 2 * S.bw1 + 2 * S.bw2 + (S.L - 1) * (S.k - 4) + 2 * (S.L - 1) +
        (S.k - 4) * (S.k - 4) + (S.k - 4) * S.sa1 + 8 * (S.k - 4) + 2 * (S.s1 - 1) +
        S.sa1 + S.sum_dp + 2 * S.sx11 + 14 ≥ 14 := by
      have p1 := Int.mul_nonneg hbw1 hdk
      have p2 := Int.mul_nonneg hdL hdk
      have p3 := Int.mul_nonneg hdk hdk
      have p4 := Int.mul_nonneg hdk hsa1
      omega
    omega
  · -- (1, 0) branch: split into disjunct 1 (origin constant 60) and disjunct 2 (origin constant 108)
    exfalso
    have hin_b12 := S.hb12 hb12
    have hin_s1 := S.hb12_not1 hb12 hb21
    rcases S.hdisj (Or.inl hb12) with hdj1 | hdj2
    · -- Disjunct 1
      have hid :
          (S.k * S.k - S.k) * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
          S.k * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
          S.k * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
          (S.k * S.k) * (S.n - (S.r + S.k)) +
          1 * (S.sa1 - S.sx11 + S.k * (S.r - S.s2) - S.sh00) +
          (S.k - 1) * (S.k * (S.r - S.L) - S.sh00) +
          S.k * (S.L - S.err2) + (S.k * S.k - S.k) * (1 - S.s1) +
          (S.k * S.k - S.k) * (S.d1 - 1) + S.k * (S.d2 - 1) =
          -(S.bw1 * (S.k - 4) * (S.k - 4) + 7 * S.bw1 * (S.k - 4) + 12 * S.bw1 +
            S.bw2 * (S.k - 4) + 4 * S.bw2 + (S.L - 1) * (S.k - 4) * (S.k - 4) +
            6 * (S.L - 1) * (S.k - 4) + 8 * (S.L - 1) + (S.k - 4) * (S.k - 4) * (S.k - 4) +
            (S.k - 4) * (S.k - 4) * S.sa1 + 12 * (S.k - 4) * (S.k - 4) + 6 * (S.k - 4) * S.sa1 +
            (S.k - 4) * S.sum_dp + (S.k - 4) * S.sx11 + 47 * (S.k - 4) +
            7 * S.sa1 + 4 * S.sum_dp + 5 * S.sx11 + 60) := by grind
      have hkc : S.k * S.k - S.k ≥ 0 := by
        have hrew : S.k * S.k - S.k = S.k * (S.k - 1) := by grind
        rw [hrew]
        exact Int.mul_nonneg (by omega) (by omega)
      have m1 := Int.mul_nonneg (by omega : S.k - 1 ≥ 0) hdj1
      have m2 := Int.mul_nonneg (by omega : S.k ≥ 0) herr_ub
      have m3 := Int.mul_nonneg hkc hin_s1
      have m4 := Int.mul_nonneg hkc (by omega : S.d1 - 1 ≥ 0)
      have m5 := Int.mul_nonneg (by omega : S.k ≥ 0) (by omega : S.d2 - 1 ≥ 0)
      have hlhs_nn :
          (S.k * S.k - S.k) * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
          S.k * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
          S.k * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
          (S.k * S.k) * (S.n - (S.r + S.k)) +
          1 * (S.sa1 - S.sx11 + S.k * (S.r - S.s2) - S.sh00) +
          (S.k - 1) * (S.k * (S.r - S.L) - S.sh00) +
          S.k * (S.L - S.err2) + (S.k * S.k - S.k) * (1 - S.s1) +
          (S.k * S.k - S.k) * (S.d1 - 1) + S.k * (S.d2 - 1) ≥ 0 := by
        rw [heq_i1, heq_i2, heq_ih, heq_n]
        omega
      have hdk2 := Int.mul_nonneg hdk hdk
      have hdk3 := Int.mul_nonneg hdk2 hdk
      have p1 := Int.mul_nonneg hbw1 hdk2
      have p2 := Int.mul_nonneg hbw1 hdk
      have p3 := Int.mul_nonneg hbw2 hdk
      have p4 := Int.mul_nonneg hdL hdk2
      have p5 := Int.mul_nonneg hdL hdk
      have p6 := Int.mul_nonneg hdk2 hsa1
      have p7 := Int.mul_nonneg hdk hsa1
      have p8 := Int.mul_nonneg hdk hsum_dp
      have p9 := Int.mul_nonneg hdk hsx11
      have hrhs_nn :
          S.bw1 * (S.k - 4) * (S.k - 4) + 7 * S.bw1 * (S.k - 4) + 12 * S.bw1 +
          S.bw2 * (S.k - 4) + 4 * S.bw2 + (S.L - 1) * (S.k - 4) * (S.k - 4) +
          6 * (S.L - 1) * (S.k - 4) + 8 * (S.L - 1) + (S.k - 4) * (S.k - 4) * (S.k - 4) +
          (S.k - 4) * (S.k - 4) * S.sa1 + 12 * (S.k - 4) * (S.k - 4) + 6 * (S.k - 4) * S.sa1 +
          (S.k - 4) * S.sum_dp + (S.k - 4) * S.sx11 + 47 * (S.k - 4) +
          7 * S.sa1 + 4 * S.sum_dp + 5 * S.sx11 + 60 ≥ 60 := by
        -- pure omega after explicit product witnesses!
        have p1a : S.bw1 * (S.k - 4) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg hbw1 hdk2
        have p2a : 7 * S.bw1 * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) p2
        have p4a : (S.L - 1) * (S.k - 4) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg hdL hdk2
        have p5a : 6 * (S.L - 1) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) p5
        have p6a : (S.k - 4) * (S.k - 4) * (S.k - 4) ≥ 0 := hdk3
        have p7a : (S.k - 4) * (S.k - 4) * S.sa1 ≥ 0 := p6
        have p8a : 12 * (S.k - 4) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hdk2
        have p9a : 6 * (S.k - 4) * S.sa1 ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) p7
        omega
      omega
    · -- Disjunct 2
      have hid :
          (S.k * S.k - S.k) * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
          (2 * S.k) * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
          (2 * S.k) * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
          (2 * S.k * S.k) * (S.n - (S.r + S.k)) +
          2 * (S.sa1 - S.sx11 + S.k * (S.r - S.s2) - S.sh00) +
          (S.k - 1) * (S.k * (S.r + S.A0 + 1) - 2 * S.sh00) +
          (-(S.k - 1) * S.k) * (S.A0 - (S.s1 + S.t - S.g - S.n - 1)) +
          (2 * S.k) * (S.L - S.err2) + (2 * S.k) * (S.r - (S.L + 1)) +
          (S.k * S.k - S.k + S.k * (S.k - 1)) * (1 - S.s1) +
          (S.k * S.k - S.k) * (S.d1 - 1) + (2 * S.k) * (S.d2 - 1) =
          -(S.bw1 * (S.k - 4) * (S.k - 4) + 7 * S.bw1 * (S.k - 4) + 12 * S.bw1 +
            2 * S.bw2 * (S.k - 4) + 8 * S.bw2 + 2 * (S.k - 4) * (S.k - 4) * (S.k - 4) +
            (S.k - 4) * (S.k - 4) * (S.r - 2) + (S.k - 4) * (S.k - 4) * S.sa1 +
            23 * (S.k - 4) * (S.k - 4) + 5 * (S.k - 4) * (S.r - 2) +
            5 * (S.k - 4) * S.sa1 + 2 * (S.k - 4) * S.sum_dp + 2 * (S.k - 4) * S.sx11 +
            87 * (S.k - 4) + 4 * (S.r - 2) + 2 * S.sa1 + 8 * S.sum_dp + 10 * S.sx11 + 108) := by grind
      have hkc : S.k * S.k - S.k ≥ 0 := by
        have : S.k * S.k - S.k = S.k * (S.k - 1) := by grind
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
      have hkc2 : S.k * S.k - S.k + S.k * (S.k - 1) ≥ 0 := by
        have : S.k * (S.k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        omega
      have m1 := Int.mul_nonneg (by omega : S.k - 1 ≥ 0) hdj2
      have m2 := Int.mul_nonneg (by omega : 2 * S.k ≥ 0) herr_ub
      have m3 := Int.mul_nonneg (by omega : 2 * S.k ≥ 0) hrL
      have m4 := Int.mul_nonneg hkc2 hin_s1
      have m5 := Int.mul_nonneg hkc (by omega : S.d1 - 1 ≥ 0)
      have m6 := Int.mul_nonneg (by omega : 2 * S.k ≥ 0) (by omega : S.d2 - 1 ≥ 0)
      have hlhs_nn :
          (S.k * S.k - S.k) * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
          (2 * S.k) * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
          (2 * S.k) * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
          (2 * S.k * S.k) * (S.n - (S.r + S.k)) +
          2 * (S.sa1 - S.sx11 + S.k * (S.r - S.s2) - S.sh00) +
          (S.k - 1) * (S.k * (S.r + S.A0 + 1) - 2 * S.sh00) +
          (-(S.k - 1) * S.k) * (S.A0 - (S.s1 + S.t - S.g - S.n - 1)) +
          (2 * S.k) * (S.L - S.err2) + (2 * S.k) * (S.r - (S.L + 1)) +
          (S.k * S.k - S.k + S.k * (S.k - 1)) * (1 - S.s1) +
          (S.k * S.k - S.k) * (S.d1 - 1) + (2 * S.k) * (S.d2 - 1) ≥ 0 := by
        rw [heq_i1, heq_i2, heq_ih, heq_n, heq_a0]
        omega
      have hdk2 := Int.mul_nonneg hdk hdk
      have hdk3 := Int.mul_nonneg hdk2 hdk
      have q1 : S.bw1 * (S.k - 4) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg hbw1 hdk2
      have q2 : 7 * S.bw1 * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hbw1 hdk)
      have q3 : 2 * S.bw2 * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hbw2 hdk)
      have q4 : 2 * (S.k - 4) * (S.k - 4) * (S.k - 4) ≥ 0 := by
        have hrew : 2 * (S.k - 4) * (S.k - 4) * (S.k - 4) = 2 * ((S.k - 4) * (S.k - 4) * (S.k - 4)) := by grind
        rw [hrew]
        exact Int.mul_nonneg (by omega) hdk3
      have q5 : (S.k - 4) * (S.k - 4) * (S.r - 2) ≥ 0 := Int.mul_nonneg hdk2 hdr
      have q6 : (S.k - 4) * (S.k - 4) * S.sa1 ≥ 0 := Int.mul_nonneg hdk2 hsa1
      have q7 : 23 * (S.k - 4) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hdk2
      have q8 : 5 * (S.k - 4) * (S.r - 2) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hdk hdr)
      have q9 : 5 * (S.k - 4) * S.sa1 ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hdk hsa1)
      have q10 : 2 * (S.k - 4) * S.sum_dp ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hdk hsum_dp)
      have q11 : 2 * (S.k - 4) * S.sx11 ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg hdk hsx11)
      omega
  · -- (1, 1) branch, origin constant 28
    exfalso
    have hin_b21 := S.hb21 hb21
    have hin_b12 := S.hb12 hb12
    have hid :
        S.k * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
        S.k * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
        2 * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
        (2 * S.k) * (S.n - (S.r + S.k)) +
        1 * (S.sa2 - S.sx11 + S.k * (S.M1 - S.s1 + 1) - S.sh00) +
        1 * (S.sa1 - S.sx11 + S.k * (S.r - S.s2) - S.sh00) +
        S.k * (S.r - S.L - S.M1) +
        S.k * (S.L - S.err2) + S.k * (S.d1 - 1) + S.k * (S.d2 - 1) =
        -(S.bw1 * (S.k - 4) + 4 * S.bw1 + S.bw2 * (S.k - 4) + 4 * S.bw2 +
          2 * (S.k - 4) * (S.k - 4) + (S.k - 4) * S.sa1 + (S.k - 4) * S.sa2 +
          15 * (S.k - 4) + S.sa1 + S.sa2 + 2 * S.sum_dp + 4 * S.sx11 + 28) := by grind
    have m1 := Int.mul_nonneg (by omega : S.k ≥ 0) hm1_ub
    have m2 := Int.mul_nonneg (by omega : S.k ≥ 0) herr_ub
    have m3 := Int.mul_nonneg (by omega : S.k ≥ 0) (by omega : S.d1 - 1 ≥ 0)
    have m4 := Int.mul_nonneg (by omega : S.k ≥ 0) (by omega : S.d2 - 1 ≥ 0)
    have hlhs_nn :
        S.k * (S.s1 + S.t - S.g - S.n - (S.sa1 + S.bw1 + S.d1)) +
        S.k * (S.s2 + S.t - S.g - S.n + S.err2 - (S.sa2 + S.bw2 + S.d2)) +
        2 * (S.sa1 + S.sa2 - S.sx11 + S.sh00 - (S.k * (S.t - S.g - 1) + S.sum_dp)) +
        (2 * S.k) * (S.n - (S.r + S.k)) +
        1 * (S.sa2 - S.sx11 + S.k * (S.M1 - S.s1 + 1) - S.sh00) +
        1 * (S.sa1 - S.sx11 + S.k * (S.r - S.s2) - S.sh00) +
        S.k * (S.r - S.L - S.M1) +
        S.k * (S.L - S.err2) + S.k * (S.d1 - 1) + S.k * (S.d2 - 1) ≥ 0 := by
      rw [heq_i1, heq_i2, heq_ih, heq_n]
      omega
    have hdk2 := Int.mul_nonneg hdk hdk
    have p1 := Int.mul_nonneg hbw1 hdk
    have p2 := Int.mul_nonneg hbw2 hdk
    have p3 : 2 * (S.k - 4) * (S.k - 4) ≥ 0 := by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) hdk2
    have p4 := Int.mul_nonneg hdk hsa1
    have p5 := Int.mul_nonneg hdk hsa2
    omega

/-- Concrete k = 3 SAT witness for `P1IndState` (confirming `k >= 4` is genuinely load-bearing). -/
def k3SatWitness : P1IndState :=
  { k := 3, r := 9, L := 7, n := 12, t := 48, g := 12, d1 := 1, d2 := 1, A0 := 24
    M1 := 2, s1 := 1, s2 := 0, bw1 := 0, bw2 := 0, sum_dp := 0, err2 := 7
    sa1 := 24, sa2 := 30, sx11 := 0, sh00 := 51, b12 := true, b21 := false
    hL := by decide, hrL := by decide, htg := by decide, hd1 := by decide, hd2 := by decide
    hM1 := by decide, hs1 := by decide, hs2 := by decide, hbw1 := by decide, hbw2 := by decide
    hsum_dp := by decide, herr2 := by decide, hsa1 := by decide, hsa2 := by decide
    hsx11 := by decide, hsh00 := by decide, hm1_ub := by decide, herr_ub := by decide
    heq_n := by decide, heq_a0 := by decide, heq_i1 := by decide, heq_i2 := by decide
    heq_ih := by decide
    hb21 := by intro h; cases h
    hb12 := by intro _; decide
    hdisj := by intro _; exact Or.inr (by decide)
    hs1_zero := by intro h; cases h
    hb21_not1 := by intro h; cases h
    hb12_not1 := by intro _ _; decide }

theorem thm_s_ind_k3_sat : k3SatWitness.k = 3 ∧ (k3SatWitness.b12 = true ∨ k3SatWitness.b21 = true) :=
  ⟨rfl, Or.inl rfl⟩

/-- Theorem 3.5 (Nonfull Extinction): prefix induction forces every prefix step to be EQ,
    collapsing G to {T} (g = 1 < 5), contradicting H(G) = 3 (g >= 5). -/
theorem thm_pillar1_nonfull_extinction
    (m g : Nat) (eqStep : Nat → Bool)
    (hg_ge5 : g ≥ 5)
    (hstep0 : eqStep 0 = true)
    (hind : ∀ i : Nat, i < m → eqStep i = true → eqStep (i + 1) = true)
    (heq_collapse : (∀ i : Nat, i ≤ m → eqStep i = true) → g = 1) : False := by
  have hall : ∀ i : Nat, i ≤ m → eqStep i = true := by
    intro i hi
    induction i with
    | zero => exact hstep0
    | succ j ih => exact hind j (by omega) (ih (by omega))
  have hg1 := heq_collapse hall
  omega

end FranklHeight5
