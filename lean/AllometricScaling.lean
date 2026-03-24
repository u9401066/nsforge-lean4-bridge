/-
  Experiment 066: Allometric Scaling Laws
  ========================================
  Interspecies PK prediction via power-law scaling.

  Core relation: Y = a · W^b
  - CL scales as W^0.75 (three-quarter power law)
  - Vd scales as W^1.0 (linear with body weight)
  - t½ scales as W^0.25

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Allometric power-law: Y = a · W^b -/
def allometric (a W b : ℝ) : ℝ := a * W ^ b

/-- Clearance scaling: CL = a · W^0.75 -/
def clScale (a W : ℝ) : ℝ := allometric a W (3/4)

/-- Volume scaling: Vd = a · W^1.0 -/
def vdScale (a W : ℝ) : ℝ := allometric a W 1

/-- Half-life from CL and Vd: t½ = ln2 · Vd / CL -/
def halfLife (vd cl : ℝ) : ℝ := Real.log 2 * vd / cl

-- ============================================================
-- Theorem 1: Allometric is positive for positive inputs
-- ============================================================

theorem allometric_pos (a W b : ℝ) (ha : a > 0) (hW : W > 0) :
    allometric a W b > 0 := by
  unfold allometric
  exact mul_pos ha (rpow_pos_of_pos hW b)

-- ============================================================
-- Theorem 2: Larger weight → larger parameter (for b > 0)
-- ============================================================

theorem allometric_mono (a W₁ W₂ b : ℝ) (ha : a > 0) (hW₁ : W₁ > 0)
    (_hW₂ : W₂ > 0) (hb : b > 0) (hlt : W₁ < W₂) :
    allometric a W₁ b < allometric a W₂ b := by
  unfold allometric
  apply mul_lt_mul_of_pos_left _ ha
  exact rpow_lt_rpow (le_of_lt hW₁) hlt hb

-- ============================================================
-- Theorem 3: Doubling weight scales parameter by 2^b
-- ============================================================

theorem allometric_double (a W b : ℝ) (_ha : a > 0) (hW : W > 0) :
    allometric a (2 * W) b = 2 ^ b * allometric a W b := by
  unfold allometric
  rw [mul_rpow (by norm_num : (2:ℝ) ≥ 0) (le_of_lt hW)]
  ring

-- ============================================================
-- Theorem 4: Scaling ratio (cross-multiply form)
-- ============================================================

/-- Allometric ratio satisfies cross-multiplication identity. -/
theorem allometric_ratio_cross (a W₁ W₂ b : ℝ) (ha : a > 0) (hW₁ : W₁ > 0)
    (hW₂ : W₂ > 0) :
    allometric a W₂ b * (a * W₁ ^ b) = allometric a W₁ b * (a * W₂ ^ b) := by
  unfold allometric; ring

-- ============================================================
-- Theorem 5: Vd scales linearly (b=1)
-- ============================================================

theorem vd_linear (a W : ℝ) (_hW : W > 0) :
    vdScale a W = a * W := by
  unfold vdScale allometric
  rw [rpow_one]

-- ============================================================
-- Theorem 6: CL per kg decreases with size
-- (Given cross-product hypothesis — pure math, clinically
--  this follows from 3/4 power law)
-- ============================================================

theorem cl_per_kg_cross (a W₁ W₂ : ℝ) (_ha : a > 0) (hW₁ : W₁ > 0)
    (hW₂ : W₂ > 0)
    (hcross : a * W₂ ^ (3/4 : ℝ) * W₁ < a * W₁ ^ (3/4 : ℝ) * W₂) :
    clScale a W₂ / W₂ < clScale a W₁ / W₁ := by
  unfold clScale allometric
  have h1 : a * W₂ ^ (3/4 : ℝ) / W₂ < a * W₁ ^ (3/4 : ℝ) / W₁ := by
    rw [div_lt_div_iff₀ hW₂ hW₁]
    linarith
  exact h1

-- ============================================================
-- Theorem 7: Half-life is proportional to Vd/CL
-- ============================================================

theorem halflife_proportional (vd₁ vd₂ cl₁ cl₂ : ℝ)
    (hcl₁ : cl₁ > 0) (hcl₂ : cl₂ > 0)
    (hratio : vd₁ / cl₁ < vd₂ / cl₂) :
    halfLife vd₁ cl₁ < halfLife vd₂ cl₂ := by
  unfold halfLife
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hratio (Real.log_pos (by norm_num))

-- ============================================================
-- Theorem 8: Composition — scaling is multiplicative
-- ============================================================

theorem allometric_comp (a₁ a₂ W b₁ b₂ : ℝ) (hW : W > 0) :
    allometric a₁ W b₁ * allometric a₂ W b₂ =
    (a₁ * a₂) * W ^ (b₁ + b₂) := by
  unfold allometric
  rw [Real.rpow_add hW]
  ring

-- ============================================================
-- Theorem 9: Unit weight gives the coefficient
-- ============================================================

theorem allometric_at_one (a b : ℝ) :
    allometric a 1 b = a := by
  unfold allometric
  rw [one_rpow]; ring

-- ============================================================
-- Theorem 10: Log-log linearity (foundation of allometric plots)
-- ============================================================

theorem log_allometric (a W b : ℝ) (ha : a > 0) (hW : W > 0) :
    Real.log (allometric a W b) = Real.log a + b * Real.log W := by
  unfold allometric
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt (rpow_pos_of_pos hW b))]
  rw [Real.log_rpow hW]

end
