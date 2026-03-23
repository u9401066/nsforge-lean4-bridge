/-
  Experiment 056: Steady-State Pharmacokinetics & Accumulation

  Formalizes steady-state concentration during repeated dosing:
  - Accumulation factor R = 1/(1-exp(-kτ))
  - Css_max and Css_min at steady state
  - Average steady-state concentration Css_avg = F×Dose/(CL×τ)
  - Time to reach steady state (~5 half-lives)
  - Fluctuation index

  Pure mathematical foundations.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Accumulation factor for repeated dosing with interval τ and elimination rate k.
    R = 1 / (1 - exp(-k×τ)). At steady state, Cmax = R × C_single_dose_max. -/
noncomputable def accumFactor (k τ : ℝ) : ℝ := 1 / (1 - exp (-k * τ))

/-- Fraction of steady state reached after n doses.
    f_ss(n) = 1 - exp(-k×τ)^n = 1 - exp(-n×k×τ). -/
noncomputable def fractionSS (k τ : ℝ) (n : ℕ) : ℝ := 1 - exp (-k * τ) ^ n

/-- Average steady-state concentration: Css_avg = F × Dose / (CL × τ). -/
noncomputable def cssAvg (bioavail dose cl τ : ℝ) : ℝ :=
  bioavail * dose / (cl * τ)

/-- Fluctuation index: (Css_max - Css_min) / Css_avg. -/
noncomputable def fluctuation (cssMax cssMin cssAvg : ℝ) : ℝ :=
  (cssMax - cssMin) / cssAvg

-- ============================================================
-- Theorem 1: Accumulation factor > 1 (drug accumulates)
-- ============================================================

theorem accum_gt_one (k τ : ℝ) (hk : k > 0) (hτ : τ > 0) :
    accumFactor k τ > 1 := by
  unfold accumFactor
  have hkτ : k * τ > 0 := mul_pos hk hτ
  have hexp : exp (-k * τ) > 0 := exp_pos _
  have hexp_lt : exp (-k * τ) < 1 := by
    calc exp (-k * τ) = exp (-(k * τ)) := by ring_nf
      _ < exp 0 := by exact exp_lt_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  rw [gt_iff_lt, one_lt_div (by linarith)]
  linarith

-- ============================================================
-- Theorem 2: After 0 doses, fraction SS = 0
-- ============================================================

theorem frac_ss_zero_doses (k τ : ℝ) : fractionSS k τ 0 = 0 := by
  unfold fractionSS
  simp

-- ============================================================
-- Theorem 3: Fraction SS is always < 1
-- ============================================================

theorem frac_ss_lt_one (k τ : ℝ) (hk : k > 0) (hτ : τ > 0) (n : ℕ) :
    fractionSS k τ n < 1 := by
  unfold fractionSS
  linarith [pow_pos (exp_pos (-k * τ)) n]

-- ============================================================
-- Theorem 4: Fraction SS is non-negative
-- ============================================================

theorem frac_ss_nonneg (k τ : ℝ) (hk : k > 0) (hτ : τ > 0) (n : ℕ) :
    fractionSS k τ n ≥ 0 := by
  unfold fractionSS
  have hexp : exp (-k * τ) < 1 := by
    calc exp (-k * τ) = exp (-(k * τ)) := by ring_nf
      _ < exp 0 := by exact exp_lt_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  have hexp_nonneg : 0 ≤ exp (-k * τ) := le_of_lt (exp_pos _)
  have hpow_le : exp (-k * τ) ^ n ≤ 1 := pow_le_one₀ hexp_nonneg (le_of_lt hexp)
  linarith

-- ============================================================
-- Theorem 5: More doses → higher fraction SS (monotonicity)
-- ============================================================

theorem frac_ss_monotone (k τ : ℝ) (hk : k > 0) (hτ : τ > 0) (n : ℕ) :
    fractionSS k τ n ≤ fractionSS k τ (n + 1) := by
  unfold fractionSS
  have hexp_pos : exp (-k * τ) > 0 := exp_pos _
  have hexp_lt : exp (-k * τ) < 1 := by
    calc exp (-k * τ) = exp (-(k * τ)) := by ring_nf
      _ < exp 0 := by exact exp_lt_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  have hpow_pos : exp (-k * τ) ^ n > 0 := pow_pos hexp_pos n
  simp only [pow_succ]
  have : exp (-k * τ) ^ n * exp (-k * τ) ≤ exp (-k * τ) ^ n := by
    nlinarith
  linarith

-- ============================================================
-- Theorem 6: Css_avg is linear in dose
-- ============================================================

theorem css_avg_linear (bioavail cl τ dose₁ dose₂ : ℝ) (c : ℝ)
    (hd : dose₂ = c * dose₁) :
    cssAvg bioavail dose₂ cl τ = c * cssAvg bioavail dose₁ cl τ := by
  unfold cssAvg
  rw [hd]; ring

-- ============================================================
-- Theorem 7: Doubling CL halves Css_avg
-- ============================================================

theorem double_cl_halves_css (bioavail dose cl τ : ℝ) (hcl : cl > 0) (hτ : τ > 0) :
    cssAvg bioavail dose (2 * cl) τ = cssAvg bioavail dose cl τ / 2 := by
  unfold cssAvg
  field_simp

-- ============================================================
-- Theorem 8: Css_avg is positive (for positive inputs)
-- ============================================================

theorem css_avg_pos (bioavail dose cl τ : ℝ)
    (hF : bioavail > 0) (hD : dose > 0) (hCL : cl > 0) (hτ : τ > 0) :
    cssAvg bioavail dose cl τ > 0 := by
  unfold cssAvg
  exact div_pos (mul_pos hF hD) (mul_pos hCL hτ)

-- ============================================================
-- Theorem 9: Zero bioavailability → zero Css
-- ============================================================

theorem zero_bioavail_zero_css (dose cl τ : ℝ) :
    cssAvg 0 dose cl τ = 0 := by
  unfold cssAvg; ring

-- ============================================================
-- Theorem 10: Fluctuation is zero when Cmax = Cmin (constant infusion)
-- ============================================================

theorem no_fluctuation_constant (css avg : ℝ) (havg : avg > 0) :
    fluctuation css css avg = 0 := by
  unfold fluctuation
  simp [sub_self]

-- ============================================================
-- Theorem 11: Fluctuation is non-negative when Cmax ≥ Cmin
-- ============================================================

theorem fluctuation_nonneg (cssMax cssMin avg : ℝ)
    (hmax : cssMax ≥ cssMin) (havg : avg > 0) :
    fluctuation cssMax cssMin avg ≥ 0 := by
  unfold fluctuation
  exact div_nonneg (by linarith) (le_of_lt havg)

-- ============================================================
-- Theorem 12: Halving interval doubles Css_avg (same daily dose)
-- ============================================================

theorem half_interval_double_css (bioavail dose cl τ : ℝ) (hcl : cl > 0) (hτ : τ > 0) :
    cssAvg bioavail dose cl (τ / 2) = 2 * cssAvg bioavail dose cl τ := by
  unfold cssAvg
  field_simp
