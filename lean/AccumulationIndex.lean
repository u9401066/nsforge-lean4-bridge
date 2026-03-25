/-
  Experiment 078: Drug Accumulation Index — Advanced Analysis

  Builds on SteadyState.lean (accumulation factor R = 1/(1-exp(-kτ))).
  This module focuses on advanced accumulation analysis:
  - Plateau fraction completion vs number of doses n
  - Recursive structure of plateau fraction
  - Peak-trough ratio at steady state = exp(k×τ)
  - Reciprocal identity of accumulation index
  - Monotonicity and convergence properties
  - Fluctuation relationships

  Pure mathematical foundations — complements SteadyState.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Accumulation index: AI = 1 / (1 - exp(-ke × τ)).
    Identical to accumFactor in SteadyState but parameterized by elimination rate ke. -/
noncomputable def accumIndex (ke τ : ℝ) : ℝ := 1 / (1 - exp (-ke * τ))

/-- Plateau fraction after n doses: f(n) = 1 - exp(-ke×τ)^n.
    Represents what fraction of steady-state concentration is reached after n doses. -/
noncomputable def plateauFrac (ke τ : ℝ) (n : ℕ) : ℝ := 1 - exp (-ke * τ) ^ n

/-- Peak-trough ratio at steady state: PTR = Css_max / Css_min.
    For first-order kinetics: PTR = exp(ke × τ). -/
noncomputable def peakTroughRatio (ke τ : ℝ) : ℝ := exp (ke * τ)

/-- Trough-to-peak fraction: the ratio Css_min / Css_max = exp(-ke × τ). -/
noncomputable def troughPeakFrac (ke τ : ℝ) : ℝ := exp (-ke * τ)

-- ============================================================
-- Theorem 1: Accumulation index is positive
-- ============================================================

theorem accumIndex_pos (ke τ : ℝ) (hke : ke > 0) (hτ : τ > 0) :
    accumIndex ke τ > 0 := by
  unfold accumIndex
  apply div_pos one_pos
  have hkτ : ke * τ > 0 := mul_pos hke hτ
  have : exp (-ke * τ) < 1 := by
    calc exp (-ke * τ) = exp (-(ke * τ)) := by ring_nf
      _ < exp 0 := exp_lt_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  linarith

-- ============================================================
-- Theorem 2: Reciprocal identity — 1/AI = 1 - exp(-ke×τ)
-- ============================================================

theorem accumIndex_inv (ke τ : ℝ) (hke : ke > 0) (hτ : τ > 0) :
    (accumIndex ke τ)⁻¹ = 1 - exp (-ke * τ) := by
  unfold accumIndex
  have hkτ : ke * τ > 0 := mul_pos hke hτ
  have hdenom : 1 - exp (-ke * τ) > 0 := by
    have : exp (-ke * τ) < 1 := by
      calc exp (-ke * τ) = exp (-(ke * τ)) := by ring_nf
        _ < exp 0 := exp_lt_exp.mpr (by nlinarith)
        _ = 1 := exp_zero
    linarith
  rw [one_div, inv_inv]

-- ============================================================
-- Theorem 3: Plateau fraction after 1 dose = 1/AI reciprocal
-- ============================================================

theorem plateauFrac_one_eq_inv_AI (ke τ : ℝ) (_hke : ke > 0) (_hτ : τ > 0) :
    plateauFrac ke τ 1 = (accumIndex ke τ)⁻¹ := by
  unfold plateauFrac accumIndex
  simp [pow_one, one_div, inv_inv]

-- ============================================================
-- Theorem 4: Plateau fraction is zero after 0 doses
-- ============================================================

theorem plateauFrac_zero (ke τ : ℝ) : plateauFrac ke τ 0 = 0 := by
  simp [plateauFrac]

-- ============================================================
-- Theorem 5: Plateau fraction is strictly less than 1
-- ============================================================

theorem plateauFrac_lt_one (ke τ : ℝ) (_hke : ke > 0) (_hτ : τ > 0) (n : ℕ) :
    plateauFrac ke τ n < 1 := by
  unfold plateauFrac
  linarith [pow_pos (exp_pos (-ke * τ)) n]

-- ============================================================
-- Theorem 6: Plateau fraction is non-negative
-- ============================================================

theorem plateauFrac_nonneg (ke τ : ℝ) (hke : ke > 0) (hτ : τ > 0) (n : ℕ) :
    plateauFrac ke τ n ≥ 0 := by
  unfold plateauFrac
  have hexp_lt : exp (-ke * τ) < 1 := by
    calc exp (-ke * τ) = exp (-(ke * τ)) := by ring_nf
      _ < exp 0 := exp_lt_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  have hexp_nn : 0 ≤ exp (-ke * τ) := le_of_lt (exp_pos _)
  have hpow_le : exp (-ke * τ) ^ n ≤ 1 := by
    exact pow_le_one₀ hexp_nn (le_of_lt hexp_lt)
  linarith

-- ============================================================
-- Theorem 7: Plateau fraction monotonically increases with doses
-- ============================================================

theorem plateauFrac_mono (ke τ : ℝ) (hke : ke > 0) (hτ : τ > 0) (n : ℕ) :
    plateauFrac ke τ n ≤ plateauFrac ke τ (n + 1) := by
  unfold plateauFrac
  have hexp_pos : exp (-ke * τ) > 0 := exp_pos _
  have hexp_lt : exp (-ke * τ) < 1 := by
    calc exp (-ke * τ) = exp (-(ke * τ)) := by ring_nf
      _ < exp 0 := exp_lt_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  simp only [pow_succ]
  nlinarith [pow_pos hexp_pos n]

-- ============================================================
-- Theorem 8: Recursive plateau fraction —
--   f(n+1) = f(n) + (1 - f(n)) × f(1)
--   "Each new dose adds f(1) of the remaining gap to steady state"
-- ============================================================

theorem plateauFrac_recursive (ke τ : ℝ) (n : ℕ) :
    plateauFrac ke τ (n + 1) =
      plateauFrac ke τ n + (1 - plateauFrac ke τ n) * plateauFrac ke τ 1 := by
  unfold plateauFrac
  simp [pow_succ]
  ring

-- ============================================================
-- Theorem 9: Peak-trough ratio > 1 for intermittent dosing
-- ============================================================

theorem peakTroughRatio_gt_one (ke τ : ℝ) (hke : ke > 0) (hτ : τ > 0) :
    peakTroughRatio ke τ > 1 := by
  unfold peakTroughRatio
  have : ke * τ > 0 := mul_pos hke hτ
  calc exp (ke * τ) > exp 0 := exp_lt_exp.mpr (by linarith)
    _ = 1 := exp_zero

-- ============================================================
-- Theorem 10: Trough-peak fraction is in (0, 1)
-- ============================================================

theorem troughPeakFrac_pos (ke τ : ℝ) :
    troughPeakFrac ke τ > 0 := by
  unfold troughPeakFrac
  exact exp_pos _

theorem troughPeakFrac_lt_one (ke τ : ℝ) (hke : ke > 0) (hτ : τ > 0) :
    troughPeakFrac ke τ < 1 := by
  unfold troughPeakFrac
  calc exp (-ke * τ) = exp (-(ke * τ)) := by ring_nf
    _ < exp 0 := exp_lt_exp.mpr (by nlinarith)
    _ = 1 := exp_zero

-- ============================================================
-- Theorem 11: PTR × trough-peak fraction = 1 (reciprocal identity)
-- ============================================================

theorem ptr_times_tpf_eq_one (ke τ : ℝ) :
    peakTroughRatio ke τ * troughPeakFrac ke τ = 1 := by
  unfold peakTroughRatio troughPeakFrac
  rw [← exp_add]
  simp [add_neg_cancel]

-- ============================================================
-- Theorem 12: Accumulation index equals 1 / plateau fraction after 1 dose
-- ============================================================

theorem accumIndex_eq_inv_plateauFrac1 (ke τ : ℝ) (_hke : ke > 0) (_hτ : τ > 0) :
    accumIndex ke τ = 1 / plateauFrac ke τ 1 := by
  unfold accumIndex plateauFrac
  simp [pow_one]
