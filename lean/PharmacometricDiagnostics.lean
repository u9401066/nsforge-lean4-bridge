/-
  Experiment 135: Pharmacometric Model Diagnostics

  Formalizes mathematical foundations of pharmacometric model diagnostics:
  - VPC (Visual Predictive Check): percentile comparison between observed and simulated data
  - OFIM (Observed vs Simulated): bias and precision metrics for simulation-based validation
  - Bootstrap confidence intervals: non-parametric resampling for parameter uncertainty

  Pure mathematical formalization — no clinical judgment involved.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Bounds.Basic

open Real

-- ============================================================
-- Helper: Sum of a list
-- ============================================================

/-- Sum of a list of reals. -/
noncomputable def listSum (l : List ℝ) : ℝ := l.foldr (· + ·) 0

-- ============================================================
-- Section 1: VPC — Visual Predictive Check
-- ============================================================

/-- VPC bias metric: mean difference between observed and simulated median. -/
noncomputable def vpcBias (obsMedian simMedian : ℝ) : ℝ := obsMedian - simMedian

/-- Prediction interval width at a given percentile. -/
noncomputable def piWidth (lower upper : ℝ) : ℝ := upper - lower

/-- Observed percentile lies within simulation interval. -/
noncomputable def obsInInterval (obsPerc simLow simHigh : ℝ) : Prop :=
  simLow ≤ obsPerc ∧ obsPerc ≤ simHigh

-- ============================================================
-- Section 2: OFIM — Observed vs Simulated
-- ============================================================

/-- Residual from OFIM comparison. -/
noncomputable def ofimResidual (obsVal simVal : ℝ) : ℝ := obsVal - simVal

/-- Relative bias (percentage). -/
noncomputable def relBias (obs sim : ℝ) (hsim : sim ≠ 0) : ℝ :=
  (obs - sim) / sim * 100

/-- Absolute difference. -/
noncomputable def absDiff (a b : ℝ) : ℝ := |a - b|

/-- Squared difference. -/
noncomputable def sqDiff (a b : ℝ) : ℝ := (a - b)^2

-- ============================================================
-- Section 3: Bootstrap Confidence Intervals
-- ============================================================

/-- Bootstrap replicate statistic. -/
noncomputable def bootstrapReplicate (data : List ℝ) (stat : List ℝ → ℝ) : ℝ :=
  stat data

/-- Bias estimate: difference between mean bootstrap estimate and original estimate. -/
noncomputable def bootstrapBias (originalEst bootstrapMean : ℝ) : ℝ :=
  bootstrapMean - originalEst

-- ============================================================
-- Section 4: Combined Diagnostic Metrics
-- ============================================================

/-- Normalized prediction discrepancy (npde) — standardized prediction error. -/
noncomputable def npde (obs sim σ : ℝ) (hσ : σ > 0) : ℝ :=
  (obs - sim) / σ

-- ============================================================
-- Theorem 1: VPC bias is zero when observed and simulated medians match
-- ============================================================

theorem vpc_bias_zero_of_equal_medians (obsMed simMed : ℝ) (heq : obsMed = simMed) :
    vpcBias obsMed simMed = 0 := by
  unfold vpcBias
  rw [heq]
  ring

-- ============================================================
-- Theorem 2: PI width is non-negative when lower ≤ upper
-- ============================================================

theorem pi_width_nonneg (lower upper : ℝ) (hle : lower ≤ upper) :
    piWidth lower upper ≥ 0 := by
  unfold piWidth
  exact sub_nonneg.mpr hle

-- ============================================================
-- Theorem 3: Zero residual means perfect OFIM match
-- ============================================================

theorem zero_residual_perfect_match (obsVal simVal : ℝ) (h : ofimResidual obsVal simVal = 0) :
    obsVal = simVal := by
  unfold ofimResidual at h
  exact sub_eq_zero.mp h

-- ============================================================
-- Theorem 4: Relative bias is zero when obs = sim (and sim ≠ 0)
-- ============================================================

theorem rel_bias_zero_when_equal (obs sim : ℝ) (hsim : sim ≠ 0) (heq : obs = sim) :
    relBias obs sim hsim = 0 := by
  unfold relBias
  rw [heq]
  simp [hsim]

-- ============================================================
-- Theorem 5: Observed percentile in interval when simLow ≤ obs ≤ simHigh
-- ============================================================

theorem obs_in_interval_def (obsPerc simLow simHigh : ℝ)
    (hlo : simLow ≤ obsPerc) (hhi : obsPerc ≤ simHigh) :
    obsInInterval obsPerc simLow simHigh := by
  exact ⟨hlo, hhi⟩

-- ============================================================
-- Theorem 6: Bootstrap bias is zero when bootstrap mean equals original
-- ============================================================

theorem bootstrap_bias_zero (origEst bootMean : ℝ) (heq : origEst = bootMean) :
    bootstrapBias origEst bootMean = 0 := by
  unfold bootstrapBias
  rw [heq]
  ring

-- ============================================================
-- Theorem 7: NPDE is zero when obs equals sim (and variance positive)
-- ============================================================

theorem npde_zero_when_equal (obs sim σ : ℝ) (hσ : σ > 0) (heq : obs = sim) :
    npde obs sim σ hσ = 0 := by
  unfold npde
  rw [heq]
  simp [hσ]

-- ============================================================
-- Theorem 8: Absolute difference is non-negative
-- ============================================================

theorem absDiff_nonneg (a b : ℝ) : absDiff a b ≥ 0 := by
  unfold absDiff
  exact abs_nonneg _

-- ============================================================
-- Theorem 9: Squared difference is non-negative
-- ============================================================

theorem sqDiff_nonneg (a b : ℝ) : sqDiff a b ≥ 0 := by
  unfold sqDiff
  exact sq_nonneg _

-- ============================================================
-- Theorem 10: NPDE is antisymmetric when obs and sim swap
-- ============================================================

theorem npde_neg_sym (obs sim σ : ℝ) (hσ : σ > 0) :
    npde sim obs σ hσ = -npde obs sim σ hσ := by
  unfold npde
  ring

-- ============================================================
-- Theorem 11: Bootstrap bias changes sign when original and bootstrap swap
-- ============================================================

theorem bootstrap_bias_neg_sym (origEst bootMean : ℝ) :
    bootstrapBias bootMean origEst = -bootstrapBias origEst bootMean := by
  unfold bootstrapBias
  ring

-- ============================================================
-- Theorem 12: listSum of concatenated lists equals sum of listSums
-- ============================================================

theorem listSum_append (l1 l2 : List ℝ) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  unfold listSum
  induction l1 with
  | nil => simp
  | cons head tail ih =>
    simp [List.append_cons, ih]
    ring
