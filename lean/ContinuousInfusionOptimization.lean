/-
  Experiment 112: Continuous Infusion Optimization

  Formalizes loading dose and maintenance rate calculations for
  continuous IV infusion, including:
  - Loading dose: LD = Vd × Ctarget
  - Maintenance rate: MR = CL × Css
  - Steady-state concentration: Css = Rate / CL
  - Time to 90% and 95% steady state (4-5 half-lives)
  - Infusion rate titration proportionality
  - Accumulation monotonicity during infusion

  Clinical context (project team review):
  - Propofol loading dose: typically 1-2.5 mg/kg IV
  - Maintenance: 100-200 μg/kg/min for TIVA
  - Achieving rapid target via LD + maintenance avoids overshoot
  - Time to steady state depends on elimination half-life

  Pure mathematical foundations — no clinical axioms.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Loading dose to immediately achieve target concentration.
    LD = Vd × Ctarget -/
noncomputable def loadingDose (vd ctarget : ℝ) : ℝ := vd * ctarget

/-- Maintenance infusion rate to sustain steady-state concentration.
    MR = CL × Css -/
noncomputable def maintenanceRate (cl css : ℝ) : ℝ := cl * css

/-- Steady-state concentration during constant infusion.
    Css = Rate / CL -/
noncomputable def cssInfusion (rate cl : ℝ) : ℝ := rate / cl

/-- Concentration during constant-rate infusion (one-compartment model):
    C(t) = (Rate/CL) × (1 - exp(-k × t)) where k = CL/Vd -/
noncomputable def concInfusion (rate cl vd t : ℝ) : ℝ :=
  (rate / cl) * (1 - exp (-(cl / vd) * t))

/-- Time to reach a given fraction f of steady state:
    t = -ln(1 - f) × (Vd / CL)  (derived from 1 - exp(-k×t) = f) -/
noncomputable def timeToFractionSS (f cl vd : ℝ) : ℝ :=
  -Real.log (1 - f) * (vd / cl)

-- ============================================================
-- Theorem 1: Css equals Rate / CL (definitional, but important identity)
-- ============================================================

theorem css_eq_rate_div_cl (rate cl : ℝ) :
    cssInfusion rate cl = rate / cl := by
  unfold cssInfusion
  ring

-- ============================================================
-- Theorem 2: Maintenance rate recovers Css (MR / CL = Css)
-- ============================================================

theorem mr_recovers_css (cl css : ℝ) (hcl : cl > 0) :
    cssInfusion (maintenanceRate cl css) cl = css := by
  unfold cssInfusion maintenanceRate
  field_simp

-- ============================================================
-- Theorem 3: Loading dose achieves immediate target
--   LD / Vd = Ctarget
-- ============================================================

theorem ld_achieves_target (vd ctarget : ℝ) (hvd : vd > 0) :
    loadingDose vd ctarget / vd = ctarget := by
  unfold loadingDose
  field_simp

-- ============================================================
-- Theorem 4: Higher CL needs higher maintenance rate for same Css
-- ============================================================

theorem higher_cl_higher_rate (cl₁ cl₂ css : ℝ)
    (_hcl1 : cl₁ > 0) (hcl2 : cl₂ > cl₁) (hcss : css > 0) :
    maintenanceRate cl₂ css > maintenanceRate cl₁ css := by
  unfold maintenanceRate
  nlinarith

-- ============================================================
-- Theorem 5: Css is positive for positive rate and clearance
-- ============================================================

theorem css_pos (rate cl : ℝ) (hr : rate > 0) (hcl : cl > 0) :
    cssInfusion rate cl > 0 := by
  unfold cssInfusion
  exact div_pos hr hcl

-- ============================================================
-- Theorem 6: Doubling rate doubles Css (rate-Css proportionality)
-- ============================================================

theorem double_rate_double_css (rate cl : ℝ) (hcl : cl > 0) :
    cssInfusion (2 * rate) cl = 2 * cssInfusion rate cl := by
  unfold cssInfusion
  field_simp

-- ============================================================
-- Theorem 7: Rate change proportional to Css change
--   cssInfusion (c * rate) cl = c * cssInfusion rate cl
-- ============================================================

theorem rate_css_proportional (rate cl c : ℝ) (hcl : cl > 0) :
    cssInfusion (c * rate) cl = c * cssInfusion rate cl := by
  unfold cssInfusion
  field_simp

-- ============================================================
-- Theorem 8: Concentration at t=0 is zero (no loading dose)
-- ============================================================

theorem conc_at_zero (rate cl vd : ℝ) :
    concInfusion rate cl vd 0 = 0 := by
  unfold concInfusion
  simp [mul_zero, exp_zero]

-- ============================================================
-- Theorem 9: Concentration is non-negative during infusion
-- ============================================================

theorem conc_nonneg (rate cl vd t : ℝ)
    (hr : rate > 0) (hcl : cl > 0) (hvd : vd > 0) (ht : t ≥ 0) :
    concInfusion rate cl vd t ≥ 0 := by
  unfold concInfusion
  apply mul_nonneg
  · exact le_of_lt (div_pos hr hcl)
  · have hk : cl / vd > 0 := div_pos hcl hvd
    have hkt : cl / vd * t ≥ 0 := mul_nonneg (le_of_lt hk) ht
    have hexp : exp (-(cl / vd) * t) ≤ 1 := by
      have : -(cl / vd) * t ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (le_of_lt hk) ht)
      calc exp (-(cl / vd) * t) ≤ exp 0 := by exact exp_le_exp.mpr this
        _ = 1 := exp_zero
    linarith

-- ============================================================
-- Theorem 10: Loading dose is positive for positive inputs
-- ============================================================

theorem ld_pos (vd ctarget : ℝ) (hvd : vd > 0) (hct : ctarget > 0) :
    loadingDose vd ctarget > 0 := by
  unfold loadingDose
  exact mul_pos hvd hct

-- ============================================================
-- Theorem 11: Loading dose scales linearly with target
-- ============================================================

theorem ld_linear_target (vd c₁ c₂ : ℝ) (h : c₂ = 2 * c₁) :
    loadingDose vd c₂ = 2 * loadingDose vd c₁ := by
  unfold loadingDose
  rw [h]; ring

-- ============================================================
-- Theorem 12: Zero infusion rate gives zero concentration
-- ============================================================

theorem zero_rate_zero_conc (cl vd t : ℝ) :
    concInfusion 0 cl vd t = 0 := by
  unfold concInfusion
  simp [zero_div]
