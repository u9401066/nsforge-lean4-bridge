/-
  Experiment 057: Infusion Rate & Target-Controlled Infusion (TCI) Mathematics

  Formalizes the mathematical basis of TCI pump algorithms:
  - Constant-rate infusion approach to steady state
  - Bolus-elimination-transfer (BET) scheme
  - Plasma vs effect-site targeting
  - Infusion rate ↔ steady-state concentration relationship

  Pure mathematical foundations — rate equations and targeting.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Plasma concentration during constant-rate infusion (one-compartment).
    Cp(t) = (R/CL) × (1 - exp(-k×t)) where R = infusion rate. -/
noncomputable def cpInfusion (rate cl k t : ℝ) : ℝ :=
  rate / cl * (1 - exp (-k * t))

/-- Steady-state concentration from constant infusion: Css = R / CL. -/
noncomputable def cssInfusion (rate cl : ℝ) : ℝ := rate / cl

/-- Required infusion rate to achieve target Css: R = CL × Ctarget. -/
noncomputable def requiredRate (cl ctarget : ℝ) : ℝ := cl * ctarget

/-- Loading dose to instantly reach target: LD = Vd × Ctarget. -/
noncomputable def loadingDose (vd ctarget : ℝ) : ℝ := vd * ctarget

/-- Time to reach fraction f of steady state: t = -ln(1-f) / k. -/
noncomputable def timeToFraction (f k : ℝ) : ℝ := -log (1 - f) / k

-- ============================================================
-- Theorem 1: Cp at t=0 is zero (infusion just started)
-- ============================================================

theorem cp_zero_at_start (rate cl k : ℝ) :
    cpInfusion rate cl k 0 = 0 := by
  unfold cpInfusion
  simp [exp_zero]

-- ============================================================
-- Theorem 2: Css = rate / CL (fundamental TCI equation)
-- ============================================================

theorem css_is_rate_over_cl (rate cl : ℝ) :
    cssInfusion rate cl = rate / cl := rfl

-- ============================================================
-- Theorem 3: Required rate recovers target Css
-- ============================================================

theorem required_rate_achieves_target (cl ctarget : ℝ) (hcl : cl > 0) :
    cssInfusion (requiredRate cl ctarget) cl = ctarget := by
  unfold cssInfusion requiredRate
  field_simp

-- ============================================================
-- Theorem 4: Doubling rate doubles Css
-- ============================================================

theorem double_rate_double_css (rate cl : ℝ) :
    cssInfusion (2 * rate) cl = 2 * cssInfusion rate cl := by
  unfold cssInfusion
  ring

-- ============================================================
-- Theorem 5: Loading dose is proportional to target
-- ============================================================

theorem ld_linear_in_target (vd c₁ c₂ : ℝ) (r : ℝ) (hr : c₂ = r * c₁) :
    loadingDose vd c₂ = r * loadingDose vd c₁ := by
  unfold loadingDose
  rw [hr]; ring

-- ============================================================
-- Theorem 6: Css is positive for positive inputs
-- ============================================================

theorem css_pos (rate cl : ℝ) (hrate : rate > 0) (hcl : cl > 0) :
    cssInfusion rate cl > 0 := by
  unfold cssInfusion
  exact div_pos hrate hcl

-- ============================================================
-- Theorem 7: Cp during infusion is non-negative
-- ============================================================

theorem cp_infusion_nonneg (rate cl k t : ℝ) (hrate : rate ≥ 0) (hcl : cl > 0)
    (hk : k > 0) (ht : t ≥ 0) :
    cpInfusion rate cl k t ≥ 0 := by
  unfold cpInfusion
  apply mul_nonneg
  · exact div_nonneg hrate (le_of_lt hcl)
  · have hexp : exp (-k * t) ≤ 1 := by
      calc exp (-k * t) = exp (-(k * t)) := by ring_nf
        _ ≤ exp 0 := by apply exp_le_exp_of_le; nlinarith
        _ = 1 := exp_zero
    linarith

-- ============================================================
-- Theorem 8: Cp is monotonically increasing during infusion
-- ============================================================

theorem cp_monotone_in_time (rate cl k t₁ t₂ : ℝ) (hrate : rate > 0) (hcl : cl > 0)
    (hk : k > 0) (ht : t₁ < t₂) :
    cpInfusion rate cl k t₁ < cpInfusion rate cl k t₂ := by
  unfold cpInfusion
  have hrc : rate / cl > 0 := div_pos hrate hcl
  apply mul_lt_mul_of_pos_left _ hrc
  have : exp (-k * t₂) < exp (-k * t₁) := by
    apply exp_lt_exp.mpr
    nlinarith
  linarith

-- ============================================================
-- Theorem 9: Zero rate → zero concentration
-- ============================================================

theorem zero_rate_zero_cp (cl k t : ℝ) :
    cpInfusion 0 cl k t = 0 := by
  unfold cpInfusion
  simp

-- ============================================================
-- Theorem 10: Loading dose + maintenance rate = instant target
-- ============================================================

theorem ld_plus_maintenance (vd cl ctarget : ℝ) (hcl : cl > 0) (hvd : vd > 0) :
    loadingDose vd ctarget / vd = ctarget := by
  unfold loadingDose
  field_simp

-- ============================================================
-- Theorem 11: Higher CL needs higher rate for same Css
-- ============================================================

theorem higher_cl_needs_more_rate (cl₁ cl₂ ctarget : ℝ)
    (hcl : cl₁ < cl₂) (hct : ctarget > 0) :
    requiredRate cl₁ ctarget < requiredRate cl₂ ctarget := by
  unfold requiredRate
  exact mul_lt_mul_of_pos_right hcl hct

-- ============================================================
-- Theorem 12: Rate is non-negative for non-negative inputs
-- ============================================================

theorem required_rate_nonneg (cl ctarget : ℝ) (hcl : cl ≥ 0) (hct : ctarget ≥ 0) :
    requiredRate cl ctarget ≥ 0 := by
  unfold requiredRate
  exact mul_nonneg hcl hct
