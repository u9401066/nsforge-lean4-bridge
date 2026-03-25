/-
  NonlinearElim.lean — Michaelis-Menten Nonlinear Elimination PK

  Capacity-limited clearance: when drug concentration is high relative to Km,
  elimination saturates and transitions from first-order to zero-order kinetics.
  Classic example: phenytoin.

  This file focuses on the **PK consequences** of Michaelis-Menten elimination:
  - Apparent clearance decreases with concentration
  - Apparent half-life increases with concentration
  - Small dose increases cause disproportionate concentration rises

  Complements EnzymeKinetics.lean (enzyme-level kinetics).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions (PK-level, complementary to EnzymeKinetics)
-- ============================================================

/-- Nonlinear elimination rate: Vmax × C / (Km + C).
    Units: amount/time (e.g. mg/h). -/
noncomputable def nlElimRate (Vmax Km C : ℝ) : ℝ :=
  Vmax * C / (Km + C)

/-- Apparent clearance: CL_app = Vmax / (Km + C).
    Decreases as C increases — the hallmark of nonlinear PK. -/
noncomputable def apparentCL (Vmax Km C : ℝ) : ℝ :=
  Vmax / (Km + C)

/-- Maximum clearance (at C → 0⁺): CL_max = Vmax / Km.
    This is the first-order clearance. -/
noncomputable def maxCL (Vmax Km : ℝ) : ℝ :=
  Vmax / Km

/-- Apparent elimination rate constant: ke_app = Vmax / (Vd × (Km + C)).
    Vd = volume of distribution. -/
noncomputable def apparentKe (Vmax Km Vd C : ℝ) : ℝ :=
  Vmax / (Vd * (Km + C))

/-- Steady-state concentration under constant infusion rate R₀:
    Css = R₀ × Km / (Vmax - R₀), valid when R₀ < Vmax. -/
noncomputable def steadyStateCss (R₀ Vmax Km : ℝ) : ℝ :=
  R₀ * Km / (Vmax - R₀)

-- ============================================================
-- Theorem 1: Elimination rate is bounded above by Vmax
-- (zero-order ceiling — saturation limit)
-- ============================================================

theorem nlElimRate_le_Vmax (Vmax Km C : ℝ) (hVmax : Vmax ≥ 0) (hKm : Km > 0) (hC : C ≥ 0) :
    nlElimRate Vmax Km C ≤ Vmax := by
  unfold nlElimRate
  rw [div_le_iff₀ (by linarith : Km + C > 0)]
  nlinarith

-- ============================================================
-- Theorem 2: Elimination rate is nonneg for nonneg inputs
-- ============================================================

theorem nlElimRate_nonneg (Vmax Km C : ℝ) (hVmax : Vmax ≥ 0) (hKm : Km > 0) (hC : C ≥ 0) :
    nlElimRate Vmax Km C ≥ 0 := by
  unfold nlElimRate
  exact div_nonneg (mul_nonneg hVmax hC) (by linarith)

-- ============================================================
-- Theorem 3: At C = 0, elimination rate = 0
-- ============================================================

theorem nlElimRate_zero (Vmax Km : ℝ) (hKm : Km > 0) :
    nlElimRate Vmax Km 0 = 0 := by
  unfold nlElimRate
  simp

-- ============================================================
-- Theorem 4: High-concentration zero-order regime
-- Gap from Vmax shrinks: Vmax - rate = Vmax × Km / (Km + C)
-- ============================================================

theorem high_conc_gap_from_Vmax (Vmax Km C : ℝ) (hKm : Km > 0) (hC : C ≥ 0) :
    Vmax - nlElimRate Vmax Km C = Vmax * Km / (Km + C) := by
  unfold nlElimRate
  have hne : Km + C ≠ 0 := ne_of_gt (by linarith : Km + C > 0)
  field_simp
  ring

-- ============================================================
-- Theorem 5: Low-concentration first-order regime
-- rate = maxCL × C − correction term
-- Equivalently: rate = (Vmax/Km) × C × Km/(Km+C)
-- ============================================================

theorem low_conc_decomposition (Vmax Km C : ℝ) (hKm : Km > 0) (hC : C ≥ 0) :
    nlElimRate Vmax Km C = maxCL Vmax Km * C - Vmax * C ^ 2 / (Km * (Km + C)) := by
  unfold nlElimRate maxCL
  have hKm_ne : (Km : ℝ) ≠ 0 := ne_of_gt hKm
  have hKmC_ne : Km + C ≠ 0 := ne_of_gt (by linarith : Km + C > 0)
  field_simp
  ring

-- ============================================================
-- Theorem 6: Apparent CL is positive
-- ============================================================

theorem apparentCL_pos (Vmax Km C : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0) (hC : C ≥ 0) :
    apparentCL Vmax Km C > 0 := by
  unfold apparentCL
  exact div_pos hVmax (by linarith)

-- ============================================================
-- Theorem 7: Apparent CL ≤ maxCL (CL decreases from maximum)
-- ============================================================

theorem apparentCL_le_maxCL (Vmax Km C : ℝ) (hVmax : Vmax ≥ 0) (hKm : Km > 0) (hC : C ≥ 0) :
    apparentCL Vmax Km C ≤ maxCL Vmax Km := by
  unfold apparentCL maxCL
  exact div_le_div_of_nonneg_left (by linarith : Vmax ≥ 0) hKm (by linarith)

-- ============================================================
-- Theorem 8: Apparent CL decreases with concentration
-- (the core nonlinearity)
-- ============================================================

theorem apparentCL_decreasing (Vmax Km C₁ C₂ : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0)
    (hC₁ : C₁ ≥ 0) (hC₂ : C₂ ≥ 0) (hlt : C₁ < C₂) :
    apparentCL Vmax Km C₂ < apparentCL Vmax Km C₁ := by
  unfold apparentCL
  exact div_lt_div_of_pos_left hVmax (by linarith : Km + C₁ > 0) (by linarith)

-- ============================================================
-- Theorem 9: Apparent ke decreases with concentration
-- (half-life extends as concentration rises)
-- ============================================================

theorem apparentKe_decreasing (Vmax Km Vd C₁ C₂ : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0)
    (hVd : Vd > 0) (hC₁ : C₁ ≥ 0) (hC₂ : C₂ ≥ 0) (hlt : C₁ < C₂) :
    apparentKe Vmax Km Vd C₂ < apparentKe Vmax Km Vd C₁ := by
  unfold apparentKe
  have h1 : Vd * (Km + C₁) > 0 := mul_pos hVd (by linarith)
  have h2 : Vd * (Km + C₂) > 0 := mul_pos hVd (by linarith)
  exact div_lt_div_of_pos_left hVmax h1 (by nlinarith)

-- ============================================================
-- Theorem 10: Rate = apparent CL × C (fundamental PK identity)
-- ============================================================

theorem nlElimRate_eq_cl_times_c (Vmax Km C : ℝ) (hKm : Km > 0) (hC : C ≥ 0) :
    nlElimRate Vmax Km C = apparentCL Vmax Km C * C := by
  unfold nlElimRate apparentCL
  have hne : Km + C ≠ 0 := ne_of_gt (by linarith : Km + C > 0)
  field_simp

-- ============================================================
-- Theorem 11: Steady-state Css is positive when R₀ < Vmax, R₀ > 0
-- ============================================================

theorem steadyStateCss_pos (R₀ Vmax Km : ℝ) (hR₀ : R₀ > 0) (hKm : Km > 0)
    (hRlt : R₀ < Vmax) :
    steadyStateCss R₀ Vmax Km > 0 := by
  unfold steadyStateCss
  exact div_pos (mul_pos hR₀ hKm) (by linarith)

-- ============================================================
-- Theorem 12: Css increases faster than infusion rate
-- (superlinear: if R₂ > R₁ then Css₂/R₂ > Css₁/R₁)
-- Equivalently: Css/R = Km/(Vmax - R), which increases with R
-- ============================================================

theorem css_superlinear (R₁ R₂ Vmax Km : ℝ) (hKm : Km > 0)
    (hR₁ : R₁ > 0) (hR₂ : R₂ > 0)
    (hR₁lt : R₁ < Vmax) (hR₂lt : R₂ < Vmax) (hlt : R₁ < R₂) :
    steadyStateCss R₁ Vmax Km / R₁ < steadyStateCss R₂ Vmax Km / R₂ := by
  unfold steadyStateCss
  have hd₁ : Vmax - R₁ > 0 := by linarith
  have hd₂ : Vmax - R₂ > 0 := by linarith
  -- Css/R = (R * Km / (Vmax - R)) / R = Km / (Vmax - R)
  have h₁ : R₁ * Km / (Vmax - R₁) / R₁ = Km / (Vmax - R₁) := by
    field_simp
  have h₂ : R₂ * Km / (Vmax - R₂) / R₂ = Km / (Vmax - R₂) := by
    field_simp
  rw [h₁, h₂]
  exact div_lt_div_of_pos_left hKm hd₂ (by linarith)
