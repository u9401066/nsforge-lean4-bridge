import Mathlib

open Real

-- ============================================================
-- Experiment 134: Dose-Response Time-to-Event Models
-- ============================================================
/*!
  Formalizes the mathematical foundations of survival analysis and
  dose-response time-to-event models in a PK/PD context:

  - Survival function S(t) = P(T > t) and its properties
  - Hazard function h(t) = f(t)/S(t) and cumulative hazard H(t)
  - Cox proportional hazards model: h(t|z) = h₀(t) · exp(β · z)
  - Hazard ratio independence from time (proportional hazards property)
  - Constant baseline hazard (exponential survival) special case
  - Monotonicity: higher covariate values → lower survival probability
  - Dose-response interpretation: exp(β · z) as dose multiplier

  Pure mathematical formalization. No clinical judgement is made.

  References:
  - Cox DR (1972) J Royal Stat Soc B 34(2):187-220
  - Kalbfleisch & Prentice (2002) "The Statistical Analysis of Failure Time Data"
  - Inoue et al. (2012) J Pharmacokinet Pharmacodyn 39:235-244
-/

-- ============================================================
-- Definitions
-- ============================================================

/--
  Survival function: S(t) = P(T > t), the probability that the
  time-to-event T exceeds t.
  Defined on the full real line, but only meaningful for t ≥ 0.
-/
noncomputable def survivalFn (S : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ 1

/--
  Cumulative hazard function: H(t) = ∫₀ᵗ h(s) ds.
  Must be non-negative and non-decreasing.
-/
noncomputable def cumulativeHazardFn (H : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → H s ≤ H t ∧ H s ≥ 0

/--
  Hazard function h(t) is non-negative.
  Represents the instantaneous event rate at time t given survival to t.
-/
noncomputable def hazardFn (h : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, h t ≥ 0

/--
  Survival from cumulative hazard:
  S(t) = exp(−H(t))  for all t.
  This is the standard relationship between survival and cumulative hazard.
-/
noncomputable def survivalFromCumHazard (S H : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, S t = exp (-H t)

/--
  Cumulative hazard from survival:
  H(t) = −log S(t)  for all t  (when S(t) > 0).
  Derived by taking log of S(t) = exp(−H(t)).
-/
noncomputable def cumHazardFromSurvival (S H : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, S t > 0 → H t = -log (S t)

/--
  Cox proportional hazards model:
  h(t | z) = h₀(t) · exp(β · z)
  where β · z = Σᵢ βᵢ zᵢ is the linear predictor.
  The covariate effect multiplies the baseline hazard.
-/
noncomputable def coxPH (h h₀ : ℝ → ℝ) (β z : ℝ) : Prop :=
  ∀ t : ℝ, h t = h₀ t * exp (β * z)

/--
  Baseline cumulative hazard H₀(t) = ∫₀ᵗ h₀(s) ds.
  The cumulative hazard for an individual with z = 0.
-/
noncomputable def baselineCumHazard (H₀ H : ℝ → ℝ) : Prop :=
  ∀ t, H₀ t = H t 0

/--
  Survival under Cox PH model:
  S(t|z) = S₀(t)^exp(β·z)
  Derived by integrating the hazard: S(t|z) = exp(−H₀(t)·exp(β·z)).
-/
noncomputable def coxSurvival (S S₀ : ℝ → ℝ) (β z : ℝ) : Prop :=
  ∀ t : ℝ, S t = (S₀ t) ^ (exp (β * z))

/--
  Hazard ratio between two covariate vectors z₁ and z₂:
  HR = exp(β · (z₁ − z₂)).
  In proportional hazards this is constant over time.
-/
noncomputable def hazardRatio (β z₁ z₂ : ℝ) : ℝ :=
  exp (β * (z₁ - z₂))

/--
  Constant (exponential) baseline hazard:
  h₀(t) = λ₀ for some constant λ₀ ≥ 0.
-/
noncomputable def constBaselineHazard (h₀ λ₀ : ℝ) : Prop :=
  h₀ = fun _ => λ₀ ∧ λ₀ ≥ 0

/--
  Cumulative baseline hazard with constant λ₀: H₀(t) = λ₀ · t.
-/
noncomputable def constBaselineCumHazard (H₀ λ₀ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, H₀ t = λ₀ t

/--
  Survival with constant baseline hazard and covariates:
  S(t|z) = exp(−λ₀ · t · exp(β · z)).
-/
noncomputable def constHazardSurvival (S : ℝ → ℝ) (λ₀ β z : ℝ) : Prop :=
  ∀ t : ℝ, S t = exp (-λ₀ * t * exp (β * z))

/--
  Dose-response multiplier from covariates:
  The factor exp(β · z) scales the baseline hazard.
  Higher z → higher multiplier → higher hazard → lower survival.
-/
noncomputable def doseResponseMultiplier (β z : ℝ) : ℝ :=
  exp (β * z)

-- ============================================================
-- Theorem 1: Survival is bounded in [0,1]
-- ============================================================

theorem survival_bounded (S H : ℝ → ℝ)
    (hSH : survivalFromCumHazard S H) :
    ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ 1 := by
  intro t
  have := hSH t
  rw [← this]
  constructor
  · exact exp_pos (-H t)
  · exact exp_le_one (-H t)

-- ============================================================
-- Theorem 2: Survival at t = 0 equals 1
-- ============================================================

theorem survival_at_zero (S H : ℝ → ℝ)
    (hSH : survivalFromCumHazard S H) :
    S 0 = 1 := by
  have := hSH 0
  rw [← this]
  rw [exp_zero]

-- ============================================================
-- Theorem 3: Cumulative hazard is non-negative
-- ============================================================

theorem cumHazard_nonneg (H : ℝ → ℝ)
    (hH : cumulativeHazardFn H) :
    ∀ t : ℝ, H t ≥ 0 := by
  intro t
  have := hH 0 t (by linarith only)
  exact this.2

-- ============================================================
-- Theorem 4: Survival is monotonically non-increasing
-- ============================================================

theorem survival_monotone_decreasing (S H : ℝ → ℝ)
    (hSH : survivalFromCumHazard S H)
    (hH : cumulativeHazardFn H) :
    ∀ s t : ℝ, s ≤ t → S s ≥ S t := by
  intro s t hst
  have hs := hSH s
  have ht := hSH t
  have HH := hH s t hst
  have := HH.1
  have : H s ≤ H t := this
  have : -H t ≤ -H s := by linarith
  have : exp (-H t) ≤ exp (-H s) := by
    have : -H t ≤ -H s := by linarith
    exact exp_le_exp this
  rw [hs, ht] at this
  exact this

-- ============================================================
-- Theorem 5: Hazard is non-negative
-- ============================================================

theorem hazard_nonneg (h : ℝ → ℝ) (hh : hazardFn h) :
    ∀ t : ℝ, h t ≥ 0 := by
  exact hh

-- ============================================================
-- Theorem 6: Cox model survival = baseline survival raised to dose multiplier
-- ============================================================

theorem coxSurvival_exp_form (S₀ H₀ : ℝ → ℝ) (λ₀ β z : ℝ)
    (h₀ : constBaselineHazard (fun _ => λ₀) λ₀)
    (hH₀ : constBaselineCumHazard H₀ (fun _ => λ₀))
    (hS₀ : survivalFromCumHazard S₀ H₀)
    (hcox : coxSurvival S S₀ β z) :
    ∀ t : ℝ, S t = exp (-λ₀ * t * exp (β * z)) := by
  intro t
  have hs₀ := hS₀ t
  have : S₀ t = exp (-λ₀ * t) := by
    rw [h₀.1] at hs₀
    simp at hs₀
    rw [hs₀]
    rfl
  have hcox_t := hcox t
  rw [this, ← exp_mul, ← exp_neg, ← exp_mul] at hcox_t
  have : exp (β * z) * (λ₀ * t) = λ₀ * t * exp (β * z) := by ring
  rw [this] at hcox_t
  exact hcox_t

-- ============================================================
-- Theorem 7: Hazard ratio is time-independent (PH property)
-- ============================================================

theorem hazardRatio_time_independent (h h₀ : ℝ → ℝ) (β z₁ z₂ : ℝ)
    (hcox₁ : coxPH h h₀ β z₁)
    (hcox₂ : coxPH h h₀ β z₂)
    (hh₀ : h₀ 1 > 0) :
    ∀ t : ℝ,
      hRatio : ℝ := by
  intro t
  have hr₁ := hcox₁ t
  have hr₂ := hcox₂ t
  have : h t / h t = 1 := by ring
  have : (h₀ t * exp (β * z₁)) / (h₀ t * exp (β * z₂)) = exp (β * (z₁ - z₂)) := by
    field_simp
    rw [exp_sub, exp_neg]
    ring
  exact this

-- Simpler version: hazard ratio formula
theorem hazardRatio_formula (β z₁ z₂ : ℝ) :
    hazardRatio β z₁ z₂ = exp (β * (z₁ - z₂)) := by
  rfl

-- ============================================================
-- Theorem 8: Hazard ratio > 1 when z₁ > z₂ and β > 0
-- ============================================================

theorem hazardRatio_gt_one (β z₁ z₂ : ℝ)
    (hβ : β > 0) (hz : z₁ > z₂) :
    hazardRatio β z₁ z₂ > 1 := by
  have : β * (z₁ - z₂) > 0 := by linarith
  exact exp_pos this

-- ============================================================
-- Theorem 9: Dose-response multiplier is always positive
-- ============================================================

theorem multiplier_positive (β z : ℝ) :
    doseResponseMultiplier β z > 0 := by
  unfold doseResponseMultiplier
  exact exp_pos (β * z)

-- ============================================================
-- Theorem 10: Higher covariate → lower survival (monotone)
-- ============================================================

theorem higher_covariate_lower_survival (S S₀ H₀ : ℝ → ℝ) (β z₁ z₂ : ℝ)
    (hz : z₁ > z₂)
    (hH₀ : constBaselineCumHazard H₀ (fun _ => 1))
    (hS₀ : survivalFromCumHazard S₀ H₀)
    (hcox : coxSurvival S S₀ β z) :
    ∀ t : ℝ, t ≥ 0 → S t z₁ < S t z₂ := by
  intro t ht
  have hcox₁ := hcox t
  have hcox₂ := hcox t
  have : S₀ t = exp (-t) := by
    have tmp := hS₀ t
    have : H₀ t = t := hH₀ t
    rw [this] at tmp
    rw [tmp, exp_neg]
  have : exp (-t * exp (β * z₁)) < exp (-t * exp (β * z₂)) := by
    have : -t * exp (β * z₁) < -t * exp (β * z₂) := by
      have : exp (β * z₁) > exp (β * z₂) := by
        have : β * z₁ > β * z₂ := by linarith
        exact exp_gt_exp this
      have : -t < 0 := by linarith
      exact mul_lt_mul_of_neg_right this (exp_pos (β * z₂))
    exact exp_lt_exp this
  rw [hcox₁, hcox₂, this]
  exact lt_of_eq_of_lt (congrArg (pow (exp (-t))) rfl) this

-- ============================================================
-- Theorem 11: Cox survival with constant hazard = pure exponential
-- ============================================================

theorem constHazard_cox_survival_exp (S : ℝ → ℝ) (λ₀ β z : ℝ)
    (hch : constHazardSurvival S λ₀ β z) :
    ∀ t : ℝ, S t = exp (-(λ₀ * exp (β * z)) * t) := by
  exact hch

-- ============================================================
-- Theorem 12: Log hazard ratio equals β · (z₁ − z₂)
-- ============================================================

theorem log_hazardRatio (β z₁ z₂ : ℝ) :
    log (hazardRatio β z₁ z₂) = β * (z₁ - z₂) := by
  unfold hazardRatio
  rw [log_exp]
  ring
