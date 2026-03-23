/-
  EnzymeKinetics.lean — Michaelis-Menten & Saturation Pharmacokinetics

  Pure mathematics: properties of Michaelis-Menten kinetics that govern
  nonlinear drug metabolism (e.g. phenytoin, ethanol, aspirin at high doses).

  v = Vmax × C / (Km + C)

  This is the foundation of capacity-limited (saturable) clearance.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- Michaelis-Menten rate: v = Vmax × C / (Km + C). -/
noncomputable def mmRate (Vmax Km C : ℝ) : ℝ :=
  Vmax * C / (Km + C)

/-- Intrinsic clearance at a given concentration: CLint = Vmax / (Km + C). -/
noncomputable def intrinsicCL (Vmax Km C : ℝ) : ℝ :=
  Vmax / (Km + C)

/-- At low concentration (C ≪ Km), rate ≈ (Vmax/Km) × C (first-order). -/
noncomputable def firstOrderRate (Vmax Km C : ℝ) : ℝ :=
  (Vmax / Km) * C

-- ============================================================
-- Theorem 1: At C = 0, rate = 0 (no substrate → no reaction)
-- ============================================================

theorem mm_zero_conc (Vmax Km : ℝ) (hKm : Km > 0) :
    mmRate Vmax Km 0 = 0 := by
  unfold mmRate
  simp [ne_of_gt hKm]

-- ============================================================
-- Theorem 2: At C = Km, rate = Vmax/2 (definition of Km)
-- ============================================================

theorem mm_half_at_Km (Vmax Km : ℝ) (hKm : Km > 0) :
    mmRate Vmax Km Km = Vmax / 2 := by
  unfold mmRate
  have hne : Km + Km ≠ 0 := by linarith
  field_simp
  ring

-- ============================================================
-- Theorem 3: Rate is always < Vmax (saturation bound)
-- ============================================================

theorem mm_lt_Vmax (Vmax Km C : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0) (hC : C > 0) :
    mmRate Vmax Km C < Vmax := by
  unfold mmRate
  rw [div_lt_iff₀ (by linarith : Km + C > 0)]
  nlinarith

-- ============================================================
-- Theorem 4: Rate is positive for positive inputs
-- ============================================================

theorem mm_pos (Vmax Km C : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0) (hC : C > 0) :
    mmRate Vmax Km C > 0 := by
  unfold mmRate
  exact div_pos (mul_pos hVmax hC) (by linarith)

-- ============================================================
-- Theorem 5: Higher concentration → higher rate (monotonicity)
-- ============================================================

theorem mm_monotone (Vmax Km C₁ C₂ : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0)
    (hC₁ : C₁ > 0) (hC₂ : C₂ > 0) (hlt : C₁ < C₂) :
    mmRate Vmax Km C₁ < mmRate Vmax Km C₂ := by
  unfold mmRate
  rw [div_lt_div_iff₀ (by linarith : Km + C₁ > 0) (by linarith : Km + C₂ > 0)]
  nlinarith [mul_pos hVmax hKm, mul_pos hVmax (sub_pos.mpr hlt)]

-- ============================================================
-- Theorem 6: Intrinsic clearance decreases with concentration
-- (saturation reduces effective clearance)
-- ============================================================

theorem cl_decreases_with_conc (Vmax Km C₁ C₂ : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0)
    (hC₁ : C₁ > 0) (hC₂ : C₂ > 0) (hlt : C₁ < C₂) :
    intrinsicCL Vmax Km C₂ < intrinsicCL Vmax Km C₁ := by
  unfold intrinsicCL
  rw [div_lt_div_iff₀ (by linarith : Km + C₂ > 0) (by linarith : Km + C₁ > 0)]
  nlinarith

-- ============================================================
-- Theorem 7: Rate = CLint × C (relationship between rate and clearance)
-- ============================================================

theorem mm_eq_cl_times_c (Vmax Km C : ℝ) (hKm : Km > 0) (hC : C > 0) :
    mmRate Vmax Km C = intrinsicCL Vmax Km C * C := by
  unfold mmRate intrinsicCL
  have hne : Km + C ≠ 0 := by linarith
  field_simp

-- ============================================================
-- Theorem 8: Double Vmax → double rate (linearity in Vmax)
-- ============================================================

theorem mm_linear_Vmax (Vmax Km C : ℝ) :
    mmRate (2 * Vmax) Km C = 2 * mmRate Vmax Km C := by
  unfold mmRate; ring

-- ============================================================
-- Theorem 9: Rate scales with Vmax
-- ============================================================

theorem mm_scale_Vmax (c Vmax Km C : ℝ) :
    mmRate (c * Vmax) Km C = c * mmRate Vmax Km C := by
  unfold mmRate; ring

-- ============================================================
-- Theorem 10: First-order approximation overestimates MM rate
-- (when C > 0, Vmax*C/Km > Vmax*C/(Km+C))
-- ============================================================

theorem first_order_overestimates (Vmax Km C : ℝ) (hVmax : Vmax > 0) (hKm : Km > 0) (hC : C > 0) :
    mmRate Vmax Km C < firstOrderRate Vmax Km C := by
  unfold mmRate firstOrderRate
  have hKmC_pos : Km + C > 0 := by linarith
  have hKm_ne : (Km : ℝ) ≠ 0 := ne_of_gt hKm
  have hKmC_ne : Km + C ≠ 0 := ne_of_gt hKmC_pos
  -- Vmax * C / (Km + C) < Vmax / Km * C
  -- Rewrite RHS as Vmax * C / Km
  have : Vmax / Km * C = Vmax * C / Km := by ring
  rw [this]
  exact div_lt_div_of_pos_left (mul_pos hVmax hC) hKm (by linarith)

-- ============================================================
-- Theorem 11: Two enzymes with same Km are additive in Vmax
-- ============================================================

theorem two_enzymes_additive (V₁ V₂ Km C : ℝ) :
    mmRate V₁ Km C + mmRate V₂ Km C = mmRate (V₁ + V₂) Km C := by
  unfold mmRate; ring

-- ============================================================
-- Theorem 12: Higher Km → lower rate (lower affinity)
-- ============================================================

theorem higher_Km_lower_rate (Vmax Km₁ Km₂ C : ℝ) (hVmax : Vmax > 0)
    (hKm₁ : Km₁ > 0) (hKm₂ : Km₂ > 0) (hC : C > 0) (hlt : Km₁ < Km₂) :
    mmRate Vmax Km₂ C < mmRate Vmax Km₁ C := by
  unfold mmRate
  rw [div_lt_div_iff₀ (by linarith : Km₂ + C > 0) (by linarith : Km₁ + C > 0)]
  nlinarith [mul_pos hVmax hC]
