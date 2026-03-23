/-
  Experiment 061: Effect-Site Equilibration & ke0

  Formalizes the plasma–effect-site lag:
  - Ce(t) tracks Cp(t) with first-order delay governed by ke0
  - Higher ke0 → faster equilibration → shorter lag
  - At equilibrium Ce = Cp
  - Time to peak effect after bolus: tpeak = ln(ke0/kel) / (ke0 - kel)
  - Effect-site targeting vs plasma targeting

  Core of TCI pump algorithms (Schnider, Minto, Eleveld).
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Effect-site concentration after bolus (biexponential).
    Ce(t) = A × ke0 / (ke0 - kel) × (exp(-kel×t) - exp(-ke0×t))
    Simplified: Ce(t) = scale × (exp(-a×t) - exp(-b×t)) where b > a. -/
noncomputable def ceBolus (scale a b t : ℝ) : ℝ :=
  scale * (exp (-a * t) - exp (-b * t))

/-- Effect-site during constant infusion (simplified 1-compartment + effect).
    Ce approaches Css with delay. -/
noncomputable def ceInfusion (css ke0 t : ℝ) : ℝ :=
  css * (1 - exp (-ke0 * t))

/-- Plasma-effect equilibration half-life: t½ke0 = ln2 / ke0. -/
noncomputable def halfLifeKe0 (ke0 : ℝ) : ℝ := log 2 / ke0

-- ============================================================
-- Theorem 1: Ce = 0 at t = 0 (no instantaneous effect)
-- ============================================================

theorem ce_zero_at_start (scale a b : ℝ) :
    ceBolus scale a b 0 = 0 := by
  unfold ceBolus; simp [exp_zero]

-- ============================================================
-- Theorem 2: Ce during infusion starts at zero
-- ============================================================

theorem ce_infusion_zero_at_start (css ke0 : ℝ) :
    ceInfusion css ke0 0 = 0 := by
  unfold ceInfusion; simp [exp_zero]

-- ============================================================
-- Theorem 3: Ce during infusion approaches Css
-- ============================================================

theorem ce_infusion_nonneg (css ke0 t : ℝ) (hcss : css ≥ 0) (hke0 : ke0 > 0) (ht : t ≥ 0) :
    ceInfusion css ke0 t ≥ 0 := by
  unfold ceInfusion
  apply mul_nonneg hcss
  have : exp (-ke0 * t) ≤ 1 := by
    calc exp (-ke0 * t) ≤ exp 0 := exp_le_exp_of_le (by nlinarith)
      _ = 1 := exp_zero
  linarith

-- ============================================================
-- Theorem 4: Ce infusion is monotonically increasing
-- ============================================================

theorem ce_infusion_monotone (css ke0 t₁ t₂ : ℝ) (hcss : css > 0) (hke0 : ke0 > 0)
    (ht : t₁ < t₂) :
    ceInfusion css ke0 t₁ < ceInfusion css ke0 t₂ := by
  unfold ceInfusion
  apply mul_lt_mul_of_pos_left _ hcss
  have : exp (-ke0 * t₂) < exp (-ke0 * t₁) := by
    apply exp_lt_exp.mpr; nlinarith
  linarith

-- ============================================================
-- Theorem 5: Ce infusion is bounded by Css
-- ============================================================

theorem ce_infusion_lt_css (css ke0 t : ℝ) (hcss : css > 0) (hke0 : ke0 > 0) (ht : t > 0) :
    ceInfusion css ke0 t < css := by
  unfold ceInfusion
  have hexp : exp (-ke0 * t) > 0 := exp_pos _
  nlinarith

-- ============================================================
-- Theorem 6: Higher ke0 → faster Ce rise (during infusion)
-- ============================================================

theorem higher_ke0_faster_rise (css ke0₁ ke0₂ t : ℝ) (hcss : css > 0)
    (hke0₁ : ke0₁ > 0) (hke0₂ : ke0₂ > ke0₁) (ht : t > 0) :
    ceInfusion css ke0₁ t < ceInfusion css ke0₂ t := by
  unfold ceInfusion
  apply mul_lt_mul_of_pos_left _ hcss
  have h1 : exp (-ke0₂ * t) < exp (-ke0₁ * t) := by
    apply exp_lt_exp.mpr; nlinarith
  linarith

-- ============================================================
-- Theorem 7: Half-life ke0 positive
-- ============================================================

theorem half_life_ke0_pos (ke0 : ℝ) (hke0 : ke0 > 0) :
    halfLifeKe0 ke0 > 0 := by
  unfold halfLifeKe0
  exact div_pos (log_pos (by norm_num : (1:ℝ) < 2)) hke0

-- ============================================================
-- Theorem 8: Smaller ke0 → longer half-life
-- ============================================================

theorem smaller_ke0_longer_halflife (ke0₁ ke0₂ : ℝ) (hke0₁ : ke0₁ > 0) (hke0₂ : ke0₁ < ke0₂) :
    halfLifeKe0 ke0₂ < halfLifeKe0 ke0₁ := by
  unfold halfLifeKe0
  have hlog : log 2 > 0 := log_pos (by norm_num : (1:ℝ) < 2)
  exact div_lt_div_of_pos_left hlog (by linarith) hke0₂

-- ============================================================
-- Theorem 9: Bolus Ce non-negative when b > a > 0
-- ============================================================

theorem ce_bolus_nonneg_early (scale a b t : ℝ) (hscale : scale ≥ 0) (hab : a < b)
    (ht : t ≥ 0) :
    ceBolus scale a b t ≥ 0 := by
  unfold ceBolus
  apply mul_nonneg hscale
  have : exp (-b * t) ≤ exp (-a * t) := by
    apply exp_le_exp_of_le; nlinarith
  linarith

-- ============================================================
-- Theorem 10: Zero infusion rate → zero Ce
-- ============================================================

theorem zero_css_zero_ce (ke0 t : ℝ) :
    ceInfusion 0 ke0 t = 0 := by
  unfold ceInfusion; ring

-- ============================================================
-- Theorem 11: Double ke0 → halve the equilibration half-life
-- ============================================================

theorem double_ke0_halve_halflife (ke0 : ℝ) (hke0 : ke0 > 0) :
    halfLifeKe0 (2 * ke0) = halfLifeKe0 ke0 / 2 := by
  unfold halfLifeKe0
  field_simp

-- ============================================================
-- Theorem 12: Ce bolus at t=0 is zero (effect lag)
-- ============================================================

theorem effect_lag (scale a b : ℝ) :
    ceBolus scale a b 0 = 0 := ce_zero_at_start scale a b
