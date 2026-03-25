/-
  BatemanAdvanced.lean — Advanced Analysis of the Bateman Function

  Extends FlipFlop.lean with deeper analytical properties of the
  Bateman equation C(t) = F×D×ka/(V×(ka-ke)) × (e^{-ke·t} - e^{-ka·t}):

  - tmax: time to peak concentration = ln(ka/ke) / (ka - ke)
  - Cmax: peak concentration as function of tmax
  - Absorption fraction dynamics and monotonicity
  - AUC for oral one-compartment model
  - Absorption ratio (ka/ke) classification
  - Absorption time estimation

  Complements FlipFlop.lean (basic Bateman, flip-flop, terminal phase).
  Reference: Gibaldi & Perrier, Pharmacokinetics (2nd ed.)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Time to maximum concentration for oral one-compartment model.
    tmax = ln(ka/ke) / (ka - ke).
    At this time, absorption rate equals elimination rate. -/
noncomputable def tmax_oral (ka ke : ℝ) : ℝ :=
  Real.log (ka / ke) / (ka - ke)

/-- Absorption ratio: ka/ke. Determines curve shape:
    > 1 for normal kinetics, < 1 for flip-flop. -/
noncomputable def absorptionRatio (ka ke : ℝ) : ℝ :=
  ka / ke

/-- Peak concentration: Bateman function evaluated at tmax.
    Cmax = A × (exp(-ke × tmax) - exp(-ka × tmax)) -/
noncomputable def cmaxValue (A ke ka : ℝ) : ℝ :=
  A * (exp (-ke * tmax_oral ka ke) - exp (-ka * tmax_oral ka ke))

/-- AUC for oral one-compartment model: F × Dose / (Vd × ke).
    Independent of absorption rate constant ka. -/
noncomputable def aucOral (F Dose Vd ke : ℝ) : ℝ :=
  F * Dose / (Vd * ke)

/-- Fraction of dose absorbed at time t: 1 - exp(-ka × t).
    Ranges from 0 (at t=0) approaching 1 (as t → ∞). -/
noncomputable def fractionAbsorbed (ka t : ℝ) : ℝ :=
  1 - exp (-ka * t)

/-- Time required for fraction f of dose to be absorbed: -ln(1-f)/ka.
    E.g., f = 0.95 gives time for 95% absorption completion. -/
noncomputable def absorptionTime (ka f : ℝ) : ℝ :=
  -Real.log (1 - f) / ka

-- ============================================================
-- Theorem 1: tmax is positive when ka > ke > 0
-- (absorption faster than elimination → well-defined peak time)
-- ============================================================

theorem tmax_oral_pos (ka ke : ℝ) (_hka : ka > 0) (hke : ke > 0) (hgt : ka > ke) :
    tmax_oral ka ke > 0 := by
  unfold tmax_oral
  apply div_pos
  · apply Real.log_pos
    exact (one_lt_div hke).mpr hgt
  · linarith

-- ============================================================
-- Theorem 2: tmax is symmetric — same value for normal/flip-flop
-- tmax(ka, ke) = tmax(ke, ka): the formula gives identical results
-- regardless of which rate constant is larger
-- ============================================================

theorem tmax_oral_symmetric (ka ke : ℝ) (hka : ka > 0) (hke : ke > 0) (hne : ka ≠ ke) :
    tmax_oral ka ke = tmax_oral ke ka := by
  unfold tmax_oral
  have h1 : ka - ke ≠ 0 := sub_ne_zero.mpr hne
  have h2 : ke - ka ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [Real.log_div (ne_of_gt hka) (ne_of_gt hke),
      Real.log_div (ne_of_gt hke) (ne_of_gt hka)]
  rw [div_eq_div_iff h1 h2]
  ring

-- ============================================================
-- Theorem 3: Fraction absorbed at t=0 is zero
-- (no absorption has occurred at time zero)
-- ============================================================

theorem fraction_absorbed_at_zero (ka : ℝ) :
    fractionAbsorbed ka 0 = 0 := by
  unfold fractionAbsorbed
  simp [mul_zero, exp_zero]

-- ============================================================
-- Theorem 4: Fraction absorbed is always strictly less than 1
-- (complete absorption is only reached asymptotically)
-- ============================================================

theorem fraction_absorbed_lt_one (ka t : ℝ) :
    fractionAbsorbed ka t < 1 := by
  unfold fractionAbsorbed
  linarith [exp_pos (-ka * t)]

-- ============================================================
-- Theorem 5: Fraction absorbed is non-negative when ka > 0, t ≥ 0
-- (exp(-ka·t) ≤ 1 when ka·t ≥ 0)
-- ============================================================

theorem fraction_absorbed_nonneg (ka t : ℝ) (hka : ka > 0) (ht : t ≥ 0) :
    fractionAbsorbed ka t ≥ 0 := by
  unfold fractionAbsorbed
  have h1 : -ka * t ≤ 0 := by nlinarith
  have h2 : exp (-ka * t) ≤ exp 0 := exp_strictMono.monotone h1
  rw [exp_zero] at h2
  linarith

-- ============================================================
-- Theorem 6: Fraction absorbed is monotone increasing in time
-- (more drug is absorbed as time progresses, for ka > 0)
-- ============================================================

theorem fraction_absorbed_monotone (ka t₁ t₂ : ℝ) (hka : ka > 0) (h : t₁ ≤ t₂) :
    fractionAbsorbed ka t₁ ≤ fractionAbsorbed ka t₂ := by
  unfold fractionAbsorbed
  have h1 : -ka * t₂ ≤ -ka * t₁ := by nlinarith
  have h2 : exp (-ka * t₂) ≤ exp (-ka * t₁) := exp_strictMono.monotone h1
  linarith

-- ============================================================
-- Theorem 7: Absorption ratio is positive when ka, ke > 0
-- ============================================================

theorem absorption_ratio_pos (ka ke : ℝ) (hka : ka > 0) (hke : ke > 0) :
    absorptionRatio ka ke > 0 := by
  unfold absorptionRatio
  exact div_pos hka hke

-- ============================================================
-- Theorem 8: Absorption ratio > 1 in normal kinetics (ka > ke)
-- (faster absorption than elimination)
-- ============================================================

theorem absorption_ratio_gt_one_normal (ka ke : ℝ) (hke : ke > 0) (hgt : ka > ke) :
    absorptionRatio ka ke > 1 := by
  unfold absorptionRatio
  exact (one_lt_div hke).mpr hgt

-- ============================================================
-- Theorem 9: Absorption ratio < 1 in flip-flop kinetics (ka < ke)
-- (slower absorption than elimination — controlled-release)
-- ============================================================

theorem absorption_ratio_lt_one_flipflop (ka ke : ℝ) (hke : ke > 0) (hlt : ka < ke) :
    absorptionRatio ka ke < 1 := by
  unfold absorptionRatio
  exact (div_lt_one hke).mpr hlt

-- ============================================================
-- Theorem 10: Oral AUC is positive for positive parameters
-- ============================================================

theorem auc_oral_pos (F Dose Vd ke : ℝ)
    (hF : F > 0) (hD : Dose > 0) (hVd : Vd > 0) (hke : ke > 0) :
    aucOral F Dose Vd ke > 0 := by
  unfold aucOral
  exact div_pos (mul_pos hF hD) (mul_pos hVd hke)

-- ============================================================
-- Theorem 11: AUC scales linearly with dose
-- (doubling the dose doubles the AUC — first-order kinetics)
-- ============================================================

theorem auc_oral_dose_linear (F Dose Vd ke c : ℝ) :
    aucOral F (c * Dose) Vd ke = c * aucOral F Dose Vd ke := by
  unfold aucOral; ring

-- ============================================================
-- Theorem 12: Absorption time is positive for valid fractions
-- (time to absorb fraction f > 0 when 0 < f < 1 and ka > 0)
-- ============================================================

theorem absorption_time_pos (ka f : ℝ) (hka : ka > 0) (hf_pos : 0 < f) (hf_lt : f < 1) :
    absorptionTime ka f > 0 := by
  unfold absorptionTime
  apply div_pos
  · have h1 : 0 < 1 - f := by linarith
    have h2 : 1 - f < 1 := by linarith
    linarith [Real.log_neg h1 h2]
  · exact hka
