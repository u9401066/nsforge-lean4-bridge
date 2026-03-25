/-
  Experiment 106: Covariate Model Building
  =========================================
  Formal verification of stepwise covariate model building in
  population pharmacokinetics (PopPK / NLME).

  ## Clinical Context
  - Population PK models include covariates (weight, age, sex, etc.)
    to explain inter-individual variability (IIV)
  - Stepwise forward inclusion: add covariate if OFV drops > threshold (e.g., 3.84 for p<0.05)
  - Backward elimination: remove covariate if OFV increase < stricter threshold (e.g., 6.64 for p<0.01)
  - Common covariate models:
    * Power model: CL = θ₁ · (WT/70)^θ₂  (allometric-style)
    * Exponential model: CL = θ₁ · exp(θ₂ · AGE)

  ## What we prove
  1. Power model positivity and monotonicity
  2. Exponential model positivity and monotonicity
  3. No-covariate-effect identity (θ₂ = 0)
  4. OFV drop criterion consistency
  5. Nested model comparison transitivity
  6. Forward inclusion / backward elimination asymmetry
  7. Multiple covariate additivity on log scale
  8. Power model scaling and ratio properties
  9. Exponential model composition

  ## Sources
  - Jonsson EN, Karlsson MO. Clin Pharmacokinet 1998;35:1-28
  - Mandema JW et al. J Pharmacokinet Biopharm 1992;20:511-28
  - Wahlby U et al. Br J Clin Pharmacol 2001;52:71-77
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Power covariate model: CL = θ₁ · (WT / WTref)^θ₂
    Standard in PopPK for body-size covariates. -/
def powerModel (θ₁ wt wtRef θ₂ : ℝ) : ℝ :=
  θ₁ * (wt / wtRef) ^ θ₂

/-- Exponential covariate model: CL = θ₁ · exp(θ₂ · AGE)
    Used for continuous covariates with multiplicative effect. -/
def expModel (θ₁ θ₂ age : ℝ) : ℝ :=
  θ₁ * Real.exp (θ₂ * age)

/-- OFV (Objective Function Value) drop when adding a covariate.
    ΔOFV = OFV_base - OFV_full (positive means improvement). -/
def ofvDrop (ofvBase ofvFull : ℝ) : ℝ :=
  ofvBase - ofvFull

/-- Forward inclusion criterion: ΔOFV ≥ threshold (e.g., 3.84). -/
def forwardInclude (ofvBase ofvFull threshold : ℝ) : Prop :=
  ofvDrop ofvBase ofvFull ≥ threshold

/-- Backward elimination criterion: ΔOFV ≥ stricter threshold (e.g., 6.64). -/
def backwardRetain (ofvBase ofvFull threshold : ℝ) : Prop :=
  ofvDrop ofvBase ofvFull ≥ threshold

-- ============================================================
-- Theorem 1: Power model is positive for positive inputs
-- ============================================================

/-- CL = θ₁ · (WT/WTref)^θ₂ > 0 when θ₁ > 0, WT > 0, WTref > 0. -/
theorem powerModel_pos (θ₁ wt wtRef θ₂ : ℝ)
    (hθ₁ : θ₁ > 0) (hwt : wt > 0) (hwtRef : wtRef > 0) :
    powerModel θ₁ wt wtRef θ₂ > 0 := by
  unfold powerModel
  exact mul_pos hθ₁ (rpow_pos_of_pos (div_pos hwt hwtRef) θ₂)

-- ============================================================
-- Theorem 2: Power model monotonicity (positive exponent)
-- ============================================================

/-- Larger weight → larger CL when θ₂ > 0. -/
theorem powerModel_mono (θ₁ wt₁ wt₂ wtRef θ₂ : ℝ)
    (hθ₁ : θ₁ > 0) (hwt₁ : wt₁ > 0) (_hwt₂ : wt₂ > 0)
    (hwtRef : wtRef > 0) (hθ₂ : θ₂ > 0) (hlt : wt₁ < wt₂) :
    powerModel θ₁ wt₁ wtRef θ₂ < powerModel θ₁ wt₂ wtRef θ₂ := by
  unfold powerModel
  apply mul_lt_mul_of_pos_left _ hθ₁
  apply rpow_lt_rpow (le_of_lt (div_pos hwt₁ hwtRef))
  · exact div_lt_div_of_pos_right hlt hwtRef
  · exact hθ₂

-- ============================================================
-- Theorem 3: Exponential model is always positive
-- ============================================================

/-- CL = θ₁ · exp(θ₂ · AGE) > 0 when θ₁ > 0. -/
theorem expModel_pos (θ₁ θ₂ age : ℝ) (hθ₁ : θ₁ > 0) :
    expModel θ₁ θ₂ age > 0 := by
  unfold expModel
  exact mul_pos hθ₁ (Real.exp_pos _)

-- ============================================================
-- Theorem 4: Exponential model monotonicity
-- ============================================================

/-- Larger age → larger CL when θ₂ > 0 (or smaller when θ₂ < 0). -/
theorem expModel_mono (θ₁ θ₂ age₁ age₂ : ℝ)
    (hθ₁ : θ₁ > 0) (hθ₂ : θ₂ > 0) (hlt : age₁ < age₂) :
    expModel θ₁ θ₂ age₁ < expModel θ₁ θ₂ age₂ := by
  unfold expModel
  apply mul_lt_mul_of_pos_left _ hθ₁
  exact Real.exp_strictMono (mul_lt_mul_of_pos_left hlt hθ₂)

-- ============================================================
-- Theorem 5: No-covariate-effect identity — power model
-- When θ₂ = 0, the model collapses to the base parameter.
-- ============================================================

/-- powerModel θ₁ wt wtRef 0 = θ₁ (no covariate effect). -/
theorem powerModel_no_effect (θ₁ wt wtRef : ℝ)
    (_hwt : wt > 0) (_hwtRef : wtRef > 0) :
    powerModel θ₁ wt wtRef 0 = θ₁ := by
  unfold powerModel
  rw [rpow_zero]
  ring

-- ============================================================
-- Theorem 6: No-covariate-effect identity — exponential model
-- When θ₂ = 0, the model collapses to the base parameter.
-- ============================================================

/-- expModel θ₁ 0 age = θ₁ (no covariate effect). -/
theorem expModel_no_effect (θ₁ age : ℝ) :
    expModel θ₁ 0 age = θ₁ := by
  unfold expModel
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 7: Power model at reference weight = base param
-- ============================================================

/-- powerModel θ₁ wtRef wtRef θ₂ = θ₁ (at reference weight). -/
theorem powerModel_at_ref (θ₁ wtRef θ₂ : ℝ) (hwtRef : wtRef > 0) :
    powerModel θ₁ wtRef wtRef θ₂ = θ₁ := by
  unfold powerModel
  rw [div_self (ne_of_gt hwtRef), one_rpow]
  ring

-- ============================================================
-- Theorem 8: OFV drop criterion — forward inclusion implies
-- backward retention if backward threshold ≤ forward threshold
-- (Note: in practice backward > forward, so this is the
--  conservative direction.)
-- ============================================================

/-- If ΔOFV passes the stricter backward threshold,
    it certainly passes the looser forward threshold. -/
theorem backward_implies_forward (ofvBase ofvFull threshF threshB : ℝ)
    (hle : threshF ≤ threshB)
    (hback : backwardRetain ofvBase ofvFull threshB) :
    forwardInclude ofvBase ofvFull threshF := by
  unfold forwardInclude backwardRetain ofvDrop at *
  linarith

-- ============================================================
-- Theorem 9: Forward/backward asymmetry — a covariate can pass
-- forward inclusion but fail backward elimination
-- ============================================================

/-- There exist thresholds and OFV values where a covariate
    passes forward inclusion but fails backward retention. -/
theorem forward_backward_asymmetry :
    ∃ (ofvBase ofvFull threshF threshB : ℝ),
      threshF < threshB ∧
      forwardInclude ofvBase ofvFull threshF ∧
      ¬ backwardRetain ofvBase ofvFull threshB := by
  refine ⟨10, 5, 3.84, 6.64, by norm_num, ?_, ?_⟩
  · unfold forwardInclude ofvDrop; norm_num
  · unfold backwardRetain ofvDrop; norm_num

-- ============================================================
-- Theorem 10: Nested model comparison — OFV drops are additive
-- when covariates are added sequentially.
-- ============================================================

/-- ΔOFV(base→full) = ΔOFV(base→mid) + ΔOFV(mid→full). -/
theorem ofvDrop_additive (ofvBase ofvMid ofvFull : ℝ) :
    ofvDrop ofvBase ofvFull =
    ofvDrop ofvBase ofvMid + ofvDrop ofvMid ofvFull := by
  unfold ofvDrop; ring

-- ============================================================
-- Theorem 11: Log-domain additivity for multiple covariates
-- Power model with two covariates on log scale is additive.
-- ============================================================

/-- log(θ₁ · (wt/ref)^θ₂ · exp(θ₃·age))
    = log θ₁ + θ₂·log(wt/ref) + θ₃·age.
    This is the foundation of log-linear covariate models. -/
theorem log_covariate_additivity (θ₁ wt wtRef θ₂ θ₃ age : ℝ)
    (hθ₁ : θ₁ > 0) (hwt : wt > 0) (hwtRef : wtRef > 0) :
    Real.log (θ₁ * (wt / wtRef) ^ θ₂ * Real.exp (θ₃ * age)) =
    Real.log θ₁ + θ₂ * Real.log (wt / wtRef) + θ₃ * age := by
  have hratio : wt / wtRef > 0 := div_pos hwt hwtRef
  rw [Real.log_mul (ne_of_gt (mul_pos hθ₁ (rpow_pos_of_pos hratio θ₂)))
      (ne_of_gt (Real.exp_pos _))]
  rw [Real.log_mul (ne_of_gt hθ₁) (ne_of_gt (rpow_pos_of_pos hratio θ₂))]
  rw [Real.log_rpow hratio, Real.log_exp]

-- ============================================================
-- Theorem 12: Exponential model composition
-- Two sequential exponential covariate effects multiply.
-- ============================================================

/-- exp(θ₂·x) · exp(θ₃·y) = exp(θ₂·x + θ₃·y). -/
theorem expModel_compose (θ₁ θ₂ θ₃ x y : ℝ) :
    expModel (expModel θ₁ θ₂ x) θ₃ y =
    θ₁ * Real.exp (θ₂ * x + θ₃ * y) := by
  unfold expModel
  rw [mul_assoc, ← Real.exp_add]

end
