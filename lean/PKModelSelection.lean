/-
  Experiment 104: PK Model Selection Criteria

  Formalizes information-theoretic and likelihood-based criteria for
  pharmacokinetic model comparison and selection:
  - AIC (Akaike Information Criterion): AIC = -2LL + 2k
  - BIC (Bayesian Information Criterion): BIC = -2LL + k × ln(n)
  - Likelihood Ratio Test (LRT) for nested models
  - Penalty monotonicity, parsimony principle, and ordering properties

  These criteria are fundamental in PK/PD modeling for choosing between
  competing structural models (e.g., 1- vs 2-compartment, covariate inclusion).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Akaike Information Criterion: AIC = -2·LL + 2·k
    where LL is the maximized log-likelihood and k is the number of parameters. -/
noncomputable def aic (ll : ℝ) (k : ℕ) : ℝ :=
  -2 * ll + 2 * (k : ℝ)

/-- Bayesian Information Criterion: BIC = -2·LL + k·ln(n)
    where n is the sample size. -/
noncomputable def bic (ll : ℝ) (k : ℕ) (n : ℕ) : ℝ :=
  -2 * ll + (k : ℝ) * Real.log (n : ℝ)

/-- AIC penalty term: 2k. -/
noncomputable def aicPenalty (k : ℕ) : ℝ :=
  2 * (k : ℝ)

/-- BIC penalty term: k·ln(n). -/
noncomputable def bicPenalty (k : ℕ) (n : ℕ) : ℝ :=
  (k : ℝ) * Real.log (n : ℝ)

/-- Objective function value (OFV) = -2·LL.
    NONMEM reports OFV; lower OFV means better fit. -/
noncomputable def ofv (ll : ℝ) : ℝ :=
  -2 * ll

/-- Likelihood ratio test statistic: ΔOFV = OFV_reduced - OFV_full = -2(LL_reduced - LL_full).
    Under H₀ (reduced model adequate), ΔOFV ~ χ²(Δdf). -/
noncomputable def lrtStat (ll_full ll_reduced : ℝ) : ℝ :=
  -2 * (ll_reduced - ll_full)

/-- AIC decomposition: AIC = OFV + 2k. -/
noncomputable def aicFromOFV (objFuncVal : ℝ) (k : ℕ) : ℝ :=
  objFuncVal + 2 * (k : ℝ)

-- ============================================================
-- Theorem 1: AIC decomposes into OFV + penalty
-- AIC(LL, k) = OFV(LL) + aicPenalty(k)
-- ============================================================

theorem aic_eq_ofv_plus_penalty (ll : ℝ) (k : ℕ) :
    aic ll k = ofv ll + aicPenalty k := by
  unfold aic ofv aicPenalty
  ring

-- ============================================================
-- Theorem 2: BIC decomposes into OFV + penalty
-- BIC(LL, k, n) = OFV(LL) + bicPenalty(k, n)
-- ============================================================

theorem bic_eq_ofv_plus_penalty (ll : ℝ) (k : ℕ) (n : ℕ) :
    bic ll k n = ofv ll + bicPenalty k n := by
  unfold bic ofv bicPenalty
  ring

-- ============================================================
-- Theorem 3: BIC penalty exceeds AIC penalty when ln(n) > 2
-- For k > 0: k·ln(n) > 2k when ln(n) > 2, i.e., n ≥ 8
-- ============================================================

theorem bic_penalty_gt_aic (k : ℕ) (n : ℕ) (hk : (k : ℝ) > 0)
    (hn : Real.log (n : ℝ) > 2) :
    bicPenalty k n > aicPenalty k := by
  unfold bicPenalty aicPenalty
  nlinarith [mul_lt_mul_of_pos_left hn hk]

-- ============================================================
-- Theorem 4: Better fit (higher LL) yields lower AIC
-- If LL₁ > LL₂ and same k, then AIC₁ < AIC₂
-- ============================================================

theorem better_fit_lower_aic (ll₁ ll₂ : ℝ) (k : ℕ) (h : ll₁ > ll₂) :
    aic ll₁ k < aic ll₂ k := by
  unfold aic
  nlinarith

-- ============================================================
-- Theorem 5: Better fit (higher LL) yields lower BIC
-- If LL₁ > LL₂ and same k, n, then BIC₁ < BIC₂
-- ============================================================

theorem better_fit_lower_bic (ll₁ ll₂ : ℝ) (k : ℕ) (n : ℕ) (h : ll₁ > ll₂) :
    bic ll₁ k n < bic ll₂ k n := by
  unfold bic
  nlinarith

-- ============================================================
-- Theorem 6: Parsimony — equal LL, fewer parameters → lower AIC
-- If LL equal, k₁ < k₂ ⟹ AIC₁ < AIC₂
-- ============================================================

theorem parsimony_aic (ll : ℝ) (k₁ k₂ : ℕ) (hk : (k₁ : ℝ) < (k₂ : ℝ)) :
    aic ll k₁ < aic ll k₂ := by
  unfold aic
  nlinarith

-- ============================================================
-- Theorem 7: AIC penalty monotonicity — more parameters, larger penalty
-- ============================================================

theorem aic_penalty_mono (k₁ k₂ : ℕ) (h : (k₁ : ℝ) < (k₂ : ℝ)) :
    aicPenalty k₁ < aicPenalty k₂ := by
  unfold aicPenalty
  linarith

-- ============================================================
-- Theorem 8: BIC penalty monotonicity (for n > 1, so ln(n) > 0)
-- ============================================================

theorem bic_penalty_mono (k₁ k₂ : ℕ) (n : ℕ) (hk : (k₁ : ℝ) < (k₂ : ℝ))
    (hn : Real.log (n : ℝ) > 0) :
    bicPenalty k₁ n < bicPenalty k₂ n := by
  unfold bicPenalty
  nlinarith

-- ============================================================
-- Theorem 9: LRT statistic non-negative when full model fits at least as well
-- If LL_full ≥ LL_reduced then ΔOFV ≥ 0
-- ============================================================

theorem lrt_stat_nonneg (ll_full ll_reduced : ℝ) (h : ll_full ≥ ll_reduced) :
    lrtStat ll_full ll_reduced ≥ 0 := by
  unfold lrtStat
  nlinarith

-- ============================================================
-- Theorem 10: LRT statistic equals OFV difference
-- ΔOFV = OFV_reduced - OFV_full
-- ============================================================

theorem lrt_eq_ofv_diff (ll_full ll_reduced : ℝ) :
    lrtStat ll_full ll_reduced = ofv ll_reduced - ofv ll_full := by
  unfold lrtStat ofv
  ring

-- ============================================================
-- Theorem 11: AIC difference between nested models relates to LRT and Δk
-- ΔAIC = AIC_full - AIC_reduced = -ΔOFV + 2·Δk = -(OFV_r - OFV_f) + 2(k_f - k_r)
-- Full model preferred (ΔAIC < 0) iff ΔOFV > 2·Δk
-- ============================================================

theorem aic_diff_eq (ll_f ll_r : ℝ) (k_f k_r : ℕ) :
    aic ll_f k_f - aic ll_r k_r =
    -(lrtStat ll_f ll_r) + 2 * ((k_f : ℝ) - (k_r : ℝ)) := by
  unfold aic lrtStat
  ring

-- ============================================================
-- Theorem 12: Full model preferred by AIC iff LRT > 2·Δk
-- AIC_full < AIC_reduced ⟺ ΔOFV > 2(k_full - k_reduced)
-- ============================================================

theorem aic_prefers_full_iff_lrt (ll_f ll_r : ℝ) (k_f k_r : ℕ) :
    aic ll_f k_f < aic ll_r k_r ↔
    lrtStat ll_f ll_r > 2 * ((k_f : ℝ) - (k_r : ℝ)) := by
  unfold aic lrtStat
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
