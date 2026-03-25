/-
  WagnerNelson.lean — Wagner-Nelson Method for Absorption Fraction Estimation

  The Wagner-Nelson method estimates the fraction of drug absorbed from
  plasma concentration-time data, assuming a one-compartment model with
  first-order elimination. The key equation:

    F_abs(t) = [C(t) + ke × AUC(0,t)] / [ke × AUC(0,∞)]

  where:
  - C(t) = plasma concentration at time t
  - ke = elimination rate constant
  - AUC(0,t) = area under the curve from 0 to t
  - AUC(0,∞) = total area under the curve

  The numerator C(t) + ke × AUC(0,t) represents the total amount absorbed
  (in Vd-normalized units): drug remaining in the body + drug eliminated.

  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Total amount absorbed up to time t (Vd-normalized):
    A_abs(t) = C(t) + ke × AUC(0,t)
    This is the numerator of the Wagner-Nelson equation.
    It represents: drug in body + drug eliminated. -/
noncomputable def wnAbsorbed (ke Ct AUCt : ℝ) : ℝ :=
  Ct + ke * AUCt

/-- Total amount available for absorption (Vd-normalized):
    A_total = ke × AUC(0,∞)
    This is the denominator of the Wagner-Nelson equation. -/
noncomputable def wnTotal (ke AUCinf : ℝ) : ℝ :=
  ke * AUCinf

/-- Fraction absorbed at time t:
    F_abs(t) = A_abs(t) / A_total
             = [C(t) + ke × AUC(0,t)] / [ke × AUC(0,∞)] -/
noncomputable def wnFabs (ke Ct AUCt AUCinf : ℝ) : ℝ :=
  wnAbsorbed ke Ct AUCt / wnTotal ke AUCinf

/-- Amount eliminated up to time t (Vd-normalized):
    A_elim(t) = ke × AUC(0,t) -/
noncomputable def wnEliminated (ke AUCt : ℝ) : ℝ :=
  ke * AUCt

-- ============================================================
-- Theorem 1: F_abs(0) = 0
-- At time zero, C(0) = 0 and AUC(0,0) = 0 for oral dosing,
-- so the fraction absorbed is zero.
-- ============================================================

theorem wn_fabs_zero (ke AUCinf : ℝ) :
    wnFabs ke 0 0 AUCinf = 0 := by
  unfold wnFabs wnAbsorbed wnTotal
  simp [zero_div]

-- ============================================================
-- Theorem 2: F_abs(∞) = 1
-- As t → ∞, C(∞) = 0 and AUC(0,∞) reaches its full value.
-- With ke > 0 and AUCinf > 0, F_abs = 1.
-- ============================================================

theorem wn_fabs_infinity (ke AUCinf : ℝ) (hke : ke ≠ 0) (hauc : AUCinf ≠ 0) :
    wnFabs ke 0 AUCinf AUCinf = 1 := by
  unfold wnFabs wnAbsorbed wnTotal
  simp
  exact ⟨hke, hauc⟩

-- ============================================================
-- Theorem 3: Mass Balance Decomposition
-- The amount absorbed equals drug in body plus drug eliminated:
--   A_abs(t) = C(t) + A_elim(t)
-- This is the fundamental mass balance of the one-compartment model.
-- ============================================================

theorem wn_mass_balance (ke Ct AUCt : ℝ) :
    wnAbsorbed ke Ct AUCt = Ct + wnEliminated ke AUCt := by
  unfold wnAbsorbed wnEliminated; ring

-- ============================================================
-- Theorem 4: F_abs as Ratio of Absorbed to Total
-- Unfolds the Wagner-Nelson equation to its explicit form.
-- ============================================================

theorem wn_fabs_explicit (ke Ct AUCt AUCinf : ℝ) :
    wnFabs ke Ct AUCt AUCinf = (Ct + ke * AUCt) / (ke * AUCinf) := by
  unfold wnFabs wnAbsorbed wnTotal; ring

-- ============================================================
-- Theorem 5: F_abs ≥ 0 when components are non-negative
-- With non-negative concentration, AUC, and ke, the fraction
-- absorbed is non-negative.
-- ============================================================

theorem wn_fabs_nonneg (ke Ct AUCt AUCinf : ℝ)
    (hke : 0 ≤ ke) (hCt : 0 ≤ Ct) (hAUCt : 0 ≤ AUCt) (hAUCinf : 0 ≤ AUCinf) :
    0 ≤ wnFabs ke Ct AUCt AUCinf := by
  unfold wnFabs wnAbsorbed wnTotal
  apply div_nonneg
  · linarith [mul_nonneg hke hAUCt]
  · exact mul_nonneg hke hAUCinf

-- ============================================================
-- Theorem 6: F_abs ≤ 1 when absorbed ≤ total
-- If the amount absorbed so far does not exceed the total,
-- then 0 ≤ F_abs ≤ 1.
-- ============================================================

theorem wn_fabs_le_one (ke Ct AUCt AUCinf : ℝ)
    (hke : 0 < ke) (hAUCinf : 0 < AUCinf)
    (h : wnAbsorbed ke Ct AUCt ≤ wnTotal ke AUCinf) :
    wnFabs ke Ct AUCt AUCinf ≤ 1 := by
  unfold wnFabs
  rw [div_le_one (by unfold wnTotal; exact mul_pos hke hAUCinf)]
  exact h

-- ============================================================
-- Theorem 7: Monotonicity — Increasing Absorbed Amount → Increasing F_abs
-- If absorption at t₂ exceeds t₁, then F_abs(t₂) ≥ F_abs(t₁).
-- Stated as: A_abs₁ ≤ A_abs₂ → F_abs₁ ≤ F_abs₂ (same denominator).
-- ============================================================

theorem wn_fabs_monotone (ke AUCinf abs1 abs2 : ℝ)
    (hke : 0 < ke) (hAUCinf : 0 < AUCinf)
    (h : abs1 ≤ abs2) :
    abs1 / wnTotal ke AUCinf ≤ abs2 / wnTotal ke AUCinf := by
  unfold wnTotal
  exact div_le_div_of_nonneg_right h (le_of_lt (mul_pos hke hAUCinf))

-- ============================================================
-- Theorem 8: At t_max, dC/dt = 0 Implies Absorption = Elimination
-- At the peak concentration, the rate of absorption equals the
-- rate of elimination: ka × A_gut(t_max) = ke × C(t_max).
-- We state this as: if rate_abs = ke × C_max, then the net
-- rate of change in the body is zero.
-- ============================================================

theorem wn_tmax_equilibrium (rate_abs ke Cmax : ℝ)
    (h : rate_abs = ke * Cmax) :
    rate_abs - ke * Cmax = 0 := by
  linarith

-- ============================================================
-- Theorem 9: Incremental Absorption Between Two Time Points
-- The incremental fraction absorbed from t₁ to t₂ is:
--   ΔF = F_abs(t₂) - F_abs(t₁)
--      = [(C₂ - C₁) + ke × (AUC₂ - AUC₁)] / [ke × AUC_inf]
-- ============================================================

theorem wn_incremental_fabs (ke C1 C2 AUC1 AUC2 AUCinf : ℝ) :
    wnFabs ke C2 AUC2 AUCinf - wnFabs ke C1 AUC1 AUCinf =
    ((C2 - C1) + ke * (AUC2 - AUC1)) / (ke * AUCinf) := by
  unfold wnFabs wnAbsorbed wnTotal
  rw [show (C2 - C1 + ke * (AUC2 - AUC1)) / (ke * AUCinf) =
      ((C2 + ke * AUC2) - (C1 + ke * AUC1)) / (ke * AUCinf) from by ring_nf]
  rw [sub_div]

-- ============================================================
-- Theorem 10: Elimination Contribution to F_abs
-- The eliminated fraction ke×AUC(0,t) / (ke×AUC(0,∞)) simplifies
-- to AUC(0,t)/AUC(0,∞) — the AUC fraction. This connects
-- Wagner-Nelson to model-independent AUC analysis.
-- ============================================================

theorem wn_elim_fraction (ke AUCt AUCinf : ℝ) (hke : ke ≠ 0) :
    wnEliminated ke AUCt / wnTotal ke AUCinf = AUCt / AUCinf := by
  unfold wnEliminated wnTotal
  rw [mul_div_mul_left _ _ hke]

-- ============================================================
-- Theorem 11: Body-Pool Contribution to F_abs
-- The fraction of dose currently in the body is C(t)/(ke×AUC∞).
-- F_abs = body fraction + eliminated fraction.
-- ============================================================

theorem wn_fabs_decomposition (ke Ct AUCt AUCinf : ℝ) :
    wnFabs ke Ct AUCt AUCinf =
    Ct / wnTotal ke AUCinf + wnEliminated ke AUCt / wnTotal ke AUCinf := by
  unfold wnFabs wnAbsorbed wnEliminated wnTotal
  rw [add_div]

-- ============================================================
-- Theorem 12: Scaling Invariance Under Vd
-- If we scale C and AUC by the same factor (e.g., converting
-- between amount and concentration via Vd), F_abs is unchanged.
-- This shows F_abs is independent of volume of distribution.
-- ============================================================

theorem wn_fabs_vd_invariant (ke Ct AUCt AUCinf α : ℝ) (hα : α ≠ 0) :
    wnFabs ke (α * Ct) (α * AUCt) (α * AUCinf) = wnFabs ke Ct AUCt AUCinf := by
  unfold wnFabs wnAbsorbed wnTotal
  have : α * Ct + ke * (α * AUCt) = α * (Ct + ke * AUCt) := by ring
  have : ke * (α * AUCinf) = α * (ke * AUCinf) := by ring
  rw [show α * Ct + ke * (α * AUCt) = α * (Ct + ke * AUCt) from by ring,
      show ke * (α * AUCinf) = α * (ke * AUCinf) from by ring]
  exact mul_div_mul_left _ _ hα
