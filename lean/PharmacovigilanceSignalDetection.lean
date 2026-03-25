/-
  Pharmacovigilance Signal Detection — Advanced Metrics

  Builds on basic PRR/ROR (see Pharmacovigilance.lean) to formalize:

  • Information Component (IC = log₂(observed/expected))
    — standard Bayesian measure used by WHO-UMC (Uppsala)
  • PRR advanced properties (monotonicity, baseline)
  • Bayesian shrinkage for sparse signal detection
  • Relationships between IC and PRR

  All results are pure mathematics; no clinical judgment encoded.
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Proportional Reporting Ratio: PRR = (a/(a+b)) / (c/(c+d))
    where a = drug-event, b = drug-nonevent, c = nondrug-event, d = nondrug-nonevent -/
noncomputable def sdPRR (a b c d : ℝ) : ℝ :=
  (a / (a + b)) / (c / (c + d))

/-- Expected count under independence in a 2×2 table:
    E(a) = (a+b)(a+c) / N  where N = a+b+c+d -/
noncomputable def sdExpected (a b c d : ℝ) : ℝ :=
  (a + b) * (a + c) / (a + b + c + d)

/-- Information Component: IC = log₂(observed / expected)
    Positive IC signals disproportionality.
    We define via natural log: IC = ln(obs/exp) / ln(2). -/
noncomputable def IC (observed expected : ℝ) : ℝ :=
  Real.log (observed / expected) / Real.log 2

/-- Bayesian shrinkage estimator: weighted average of observed ratio
    and prior. With n observations and prior strength κ:
    shrunk = (n * obs_ratio + κ * prior) / (n + κ) -/
noncomputable def bayesShrinkage (obs_ratio prior n κ : ℝ) : ℝ :=
  (n * obs_ratio + κ * prior) / (n + κ)

-- ============================================================
-- Theorem 1: IC > 0 when observed exceeds expected
-- ============================================================

theorem ic_pos_of_obs_gt_exp (obs exp : ℝ)
    (hobs : obs > 0) (hexp : exp > 0) (hgt : obs > exp) :
    IC obs exp > 0 := by
  unfold IC
  apply div_pos
  · rw [Real.log_pos_iff (le_of_lt (div_pos hobs hexp))]
    exact (one_lt_div hexp).mpr hgt
  · exact Real.log_pos (by norm_num : (1 : ℝ) < 2)

-- ============================================================
-- Theorem 2: IC = 0 when observed equals expected
-- ============================================================

theorem ic_zero_of_obs_eq_exp (obs : ℝ) (hobs : obs > 0) :
    IC obs obs = 0 := by
  unfold IC
  rw [div_self (ne_of_gt hobs), Real.log_one, zero_div]

-- ============================================================
-- Theorem 3: IC < 0 when observed is below expected
-- ============================================================

theorem ic_neg_of_obs_lt_exp (obs exp : ℝ)
    (hobs : obs > 0) (hexp : exp > 0) (hlt : obs < exp) :
    IC obs exp < 0 := by
  unfold IC
  apply div_neg_of_neg_of_pos
  · rw [Real.log_neg_iff (div_pos hobs hexp)]
    exact (div_lt_one hexp).mpr hlt
  · exact Real.log_pos (by norm_num : (1 : ℝ) < 2)

-- ============================================================
-- Theorem 4: IC is monotone increasing in observed count
-- ============================================================

theorem ic_mono_obs (o₁ o₂ exp : ℝ)
    (ho₁ : o₁ > 0) (_ho₂ : o₂ > 0) (hexp : exp > 0)
    (hlt : o₁ < o₂) :
    IC o₁ exp < IC o₂ exp := by
  unfold IC
  have hlog2 : Real.log 2 > 0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply div_lt_div_of_pos_right _ hlog2
  apply Real.log_lt_log (div_pos ho₁ hexp)
  exact div_lt_div_of_pos_right hlt hexp

-- ============================================================
-- Theorem 5: PRR = 1 baseline — equal rates means no signal
-- ============================================================

theorem prr_baseline_no_signal (a b c d : ℝ)
    (_hcd : c + d > 0) (hrate : c / (c + d) > 0)
    (heq : a / (a + b) = c / (c + d)) :
    sdPRR a b c d = 1 := by
  unfold sdPRR
  rw [heq, div_self (ne_of_gt hrate)]

-- ============================================================
-- Theorem 6: PRR monotonicity — more cases, higher PRR
-- (holding b, c, d fixed, increasing a shifts rate up)
-- ============================================================

theorem prr_mono_in_cases (a₁ a₂ b c d : ℝ)
    (ha₁ : a₁ ≥ 0) (ha₂ : a₂ > 0) (hb : b > 0)
    (hc : c > 0) (hd : d > 0)
    (hlt : a₁ < a₂) :
    sdPRR a₁ b c d < sdPRR a₂ b c d := by
  unfold sdPRR
  have hcd : c + d > 0 := by linarith
  have hrate_cd : c / (c + d) > 0 := div_pos hc hcd
  apply div_lt_div_of_pos_right _ hrate_cd
  have hab₁ : a₁ + b > 0 := by linarith
  have hab₂ : a₂ + b > 0 := by linarith
  -- a₁/(a₁+b) < a₂/(a₂+b) when a₁ < a₂ and b > 0
  rw [div_lt_div_iff₀ hab₁ hab₂]
  nlinarith

-- ============================================================
-- Theorem 7: Expected count formula is positive
-- ============================================================

theorem expected_pos (a b c d : ℝ)
    (hab : a + b > 0) (hac : a + c > 0) (hN : a + b + c + d > 0) :
    sdExpected a b c d > 0 := by
  unfold sdExpected
  exact div_pos (mul_pos hab hac) hN

-- ============================================================
-- Theorem 8: Shrinkage lies between observed ratio and prior
-- (when n > 0 and κ > 0)
-- ============================================================

theorem shrinkage_between_obs_prior (obs_ratio prior n κ : ℝ)
    (hn : n > 0) (hκ : κ > 0) (hlt : prior < obs_ratio) :
    prior < bayesShrinkage obs_ratio prior n κ ∧
    bayesShrinkage obs_ratio prior n κ < obs_ratio := by
  unfold bayesShrinkage
  have hnk : n + κ > 0 := by linarith
  constructor
  · rw [lt_div_iff₀ hnk]
    nlinarith
  · rw [div_lt_iff₀ hnk]
    nlinarith

-- ============================================================
-- Theorem 9: Large sample — shrinkage converges to observed
-- (as n grows relative to κ, weight on prior vanishes)
-- Formally: shrinkage at (c*n) approaches obs_ratio as c → ∞
-- We show: |shrinkage(cn) - obs| = κ|obs - prior|/(cn + κ)
-- ============================================================

theorem shrinkage_error_formula (obs_ratio prior n κ : ℝ)
    (hn : n > 0) (hκ : κ > 0) :
    bayesShrinkage obs_ratio prior n κ - obs_ratio =
    κ * (prior - obs_ratio) / (n + κ) := by
  unfold bayesShrinkage
  field_simp
  ring

-- ============================================================
-- Theorem 10: Small sample — shrinkage converges to prior
-- Formally: when n = 0, shrinkage = prior
-- ============================================================

theorem shrinkage_at_zero_obs (obs_ratio prior κ : ℝ) (hκ : κ > 0) :
    bayesShrinkage obs_ratio prior 0 κ = prior := by
  unfold bayesShrinkage
  simp
  rw [mul_comm κ prior, mul_div_cancel_of_imp]
  intro h; exact absurd h (ne_of_gt hκ)

-- ============================================================
-- Theorem 11: IC additivity for independent signals
-- IC(o₁/e₁) + IC(o₂/e₂) = IC((o₁·o₂)/(e₁·e₂))
-- (log₂ is additive under multiplication)
-- ============================================================

theorem ic_additivity (o₁ e₁ o₂ e₂ : ℝ)
    (ho₁ : o₁ > 0) (he₁ : e₁ > 0) (ho₂ : o₂ > 0) (he₂ : e₂ > 0) :
    IC o₁ e₁ + IC o₂ e₂ = IC (o₁ * o₂) (e₁ * e₂) := by
  unfold IC
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hd1 : o₁ / e₁ ≠ 0 := ne_of_gt (div_pos ho₁ he₁)
  have hd2 : o₂ / e₂ ≠ 0 := ne_of_gt (div_pos ho₂ he₂)
  field_simp
  rw [mul_div_mul_comm, ← Real.log_mul hd1 hd2]

-- ============================================================
-- Theorem 12: PRR > 1 iff drug rate exceeds background rate
-- ============================================================

theorem prr_gt_one_iff_disproportionality (a b c d : ℝ)
    (_hab : a + b > 0) (hcd : c + d > 0) (hc : c > 0) :
    sdPRR a b c d > 1 ↔ a / (a + b) > c / (c + d) := by
  unfold sdPRR
  have hrate : c / (c + d) > 0 := div_pos hc hcd
  rw [gt_iff_lt, lt_div_iff₀ hrate, one_mul]
