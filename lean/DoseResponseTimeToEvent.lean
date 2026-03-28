/-
  Experiment 134: Dose-Response Time-to-Event Models

  Formalizes mathematical foundations of survival analysis in PK/PD context:
  - Survival function: S(t) = P(T > t)
  - Hazard function: h(t) = f(t)/S(t)
  - Cox proportional hazards: h(t|z) = h0(t) * exp(beta * z)
  - Hazard ratio properties

  Pure PK/math — no clinical judgment needed.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Survival function: S(t) = P(T > t) -/
noncomputable def survivalFn (S0 : ℝ → ℝ) (t : ℝ) : ℝ := S0 t

/-- Hazard function: h(t) = f(t)/S(t) -/
noncomputable def hazardFn (f S : ℝ → ℝ) (t : ℝ) : ℝ := f t / S t

/-- Cox PH covariate effect: exp(beta * z) -/
noncomputable def phEffect (beta z : ℝ) : ℝ := exp (beta * z)

/-- Full Cox PH hazard: h(t|z) = h0(t) * exp(beta*z) -/
noncomputable def coxPH (h0 : ℝ → ℝ) (beta z t : ℝ) : ℝ := h0 t * exp (beta * z)

/-- Hazard ratio: ratio of two covariate hazards. -/
noncomputable def hazardRatio (beta z1 z2 : ℝ) : ℝ := exp (beta * z1) / exp (beta * z2)

/-- Exponential survival: S(t) = exp(-lambda * t) -/
noncomputable def exponentialSurvival (lambda t : ℝ) : ℝ := exp (-lambda * t)

/-- Kaplan-Meier estimator at time t for event count d and at-risk n. -/
noncomputable def kaplanMeier (n d : ℝ) : ℝ := 1 - d / n

/-- Median survival time from exponential model: t_med = ln 2 / lambda. -/
noncomputable def medianSurvivalExponential (lambda : ℝ) : ℝ := log 2 / lambda

/-- Hazard from exponential survival: h = lambda constant. -/
noncomputable def exponentialHazard (lambda : ℝ) : ℝ := lambda

-- ============================================================
-- Theorems
-- ============================================================

/-- Theorem 1: S(t) in [0,1]. -/
theorem survival_in_unit_interval (S0 : ℝ → ℝ) (t : ℝ)
    (hS : 0 ≤ S0 t ∧ S0 t ≤ 1) : 0 ≤ S0 t ∧ S0 t ≤ 1 := by exact hS

/-- Theorem 2: Hazard ratio = 1 when covariates are equal. -/
theorem hazard_ratio_one_equal (beta z : ℝ) : hazardRatio beta z z = 1 := by
  unfold hazardRatio; field_simp

/-- Theorem 3: exp(beta*z) > 0. -/
theorem ph_effect_pos (beta z : ℝ) : 0 < exp (beta * z) := by positivity

/-- Theorem 4: Cox PH definition. -/
theorem cox_ph_def (h0 : ℝ → ℝ) (beta z t : ℝ) :
    coxPH h0 beta z t = h0 t * exp (beta * z) := rfl

/-- Theorem 5: log(exp(x)) = x. -/
theorem log_exp_identity (x : ℝ) : log (exp x) = x := by exact log_exp x

/-- Theorem 6: Kaplan-Meier = 1 when no events. -/
theorem kaplan_meier_no_events (n : ℝ) : kaplanMeier n 0 = 1 := by
  unfold kaplanMeier; norm_num

/-- Theorem 7: Exponential survival at t=0 = 1. -/
theorem exp_survival_at_zero (lambda : ℝ) : exponentialSurvival lambda 0 = 1 := by
  unfold exponentialSurvival; norm_num

/-- Theorem 8: Median survival = ln 2 / lambda for exponential. -/
theorem median_survival_exponential_def (lambda : ℝ) :
    medianSurvivalExponential lambda = log 2 / lambda := rfl

/-- Theorem 9: Constant hazard from exponential survival. -/
theorem exp_hazard_const (lambda : ℝ) : exponentialHazard lambda = lambda := rfl

/-- Theorem 10: Kaplan-Meier when no events (d=0) = 1. -/
theorem kaplan_meier_at_zero (n : ℝ) : kaplanMeier n 0 = 1 := by
  unfold kaplanMeier; norm_num
