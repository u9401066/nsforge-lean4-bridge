/-
  CircadianDrugExposure.lean — Circadian Rhythm Drug Exposure Modeling

  Extends chronopharmacology to drug concentration and exposure:
  - Time-varying elimination rate from cosine chronoPK model
  - Monoexponential concentration decay and its properties
  - AUC independence from dosing time in linear PK systems
  - Peak/trough concentration optimization under circadian variation

  Clinical relevance:
  - Chronotherapy: optimizing dosing time for efficacy/safety
  - Circadian CL variation affects aminoglycosides, methotrexate, 5-FU
  - For linear PK, total exposure (AUC) = Dose / CL_mean (dosing-time independent)
  - Peak and trough concentrations DO depend on when the dose is given
  - Dosing during CL_min phase → higher peak, slower elimination
  - Dosing during CL_max phase → lower peak, faster elimination
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Time-varying elimination rate constant under circadian CL variation.
    k(t) = CL(t) / V = (CL_mean / V) × (1 + A·cos(ωt - φ))
    where CL_mean is the 24h-average clearance, A ∈ [0,1) is the
    relative amplitude of circadian variation, V is volume of distribution. -/
noncomputable def circadianK (CL_mean A ω φ V t : ℝ) : ℝ :=
  CL_mean * (1 + A * cos (ω * t - φ)) / V

/-- Peak (initial) concentration immediately after IV bolus injection. -/
noncomputable def peakConc (Dose V : ℝ) : ℝ := Dose / V

/-- Concentration after monoexponential decay with constant rate k
    over time interval Δt: C(Δt) = C₀ × e^{-k·Δt}. -/
noncomputable def concDecay (C₀ k Δt : ℝ) : ℝ := C₀ * exp (-k * Δt)

/-- Area under the curve for linear one-compartment IV bolus PK.
    AUC = Dose / CL. For linear PK systems, this depends only on the
    mean clearance, NOT on circadian phase or dosing time. -/
noncomputable def aucLinearPK (Dose CL : ℝ) : ℝ := Dose / CL

/-- Trough concentration at end of a dosing interval τ
    (single dose, one-compartment, constant k approximation). -/
noncomputable def troughConc (Dose V k τ : ℝ) : ℝ :=
  (Dose / V) * exp (-k * τ)

/-- Exposure ratio when clearance changes from CL₁ to CL₂.
    For linear PK: AUC₁/AUC₂ = CL₂/CL₁. -/
noncomputable def exposureRatio (CL₁ CL₂ : ℝ) : ℝ := CL₂ / CL₁

-- ============================================================
-- Theorem 1: Circadian elimination rate is positive
-- ============================================================

/-- The circadian-modulated elimination rate k(t) is positive at all times,
    provided the amplitude A < 1 (ensuring CL never reaches zero). -/
theorem circadianK_pos (CL_mean A ω φ V t : ℝ)
    (hCL : CL_mean > 0) (hV : V > 0)
    (hA_nn : 0 ≤ A) (hA_lt : A < 1) :
    circadianK CL_mean A ω φ V t > 0 := by
  unfold circadianK
  apply div_pos _ hV
  apply mul_pos hCL
  have hcos : -1 ≤ cos (ω * t - φ) := neg_one_le_cos _
  have : A * (-1) ≤ A * cos (ω * t - φ) := mul_le_mul_of_nonneg_left hcos hA_nn
  nlinarith

-- ============================================================
-- Theorem 2: Peak concentration is positive
-- ============================================================

/-- Peak concentration after IV bolus is positive when dose and
    volume are positive. -/
theorem peakConc_pos (Dose V : ℝ)
    (hD : Dose > 0) (hV : V > 0) :
    peakConc Dose V > 0 := by
  unfold peakConc
  exact div_pos hD hV

-- ============================================================
-- Theorem 3: Concentration remains positive during decay
-- ============================================================

/-- Drug concentration remains strictly positive at all times during
    monoexponential elimination (fundamental PK positivity). -/
theorem concDecay_pos (C₀ k Δt : ℝ) (hC : C₀ > 0) :
    concDecay C₀ k Δt > 0 := by
  unfold concDecay
  exact mul_pos hC (exp_pos _)

-- ============================================================
-- Theorem 4: Concentration strictly decreases during elimination
-- ============================================================

/-- After a positive elimination rate over positive time, the
    concentration is strictly below the initial value. -/
theorem concDecay_lt_initial (C₀ k Δt : ℝ)
    (hC : C₀ > 0) (hk : k > 0) (hΔt : Δt > 0) :
    concDecay C₀ k Δt < C₀ := by
  unfold concDecay
  have harg : -k * Δt < 0 := by nlinarith
  have hexp : exp (-k * Δt) < exp 0 := by
    exact exp_strictMono harg
  rw [exp_zero] at hexp
  nlinarith [exp_pos (-k * Δt)]

-- ============================================================
-- Theorem 5: Longer elapsed time → lower concentration
-- ============================================================

/-- Concentration is a strictly decreasing function of time:
    if t₁ < t₂, then C(t₂) < C(t₁). Models the clinical principle
    that drug levels fall monotonically between doses. -/
theorem concDecay_mono_time (C₀ k t₁ t₂ : ℝ)
    (hC : C₀ > 0) (hk : k > 0) (ht : t₁ < t₂) :
    concDecay C₀ k t₂ < concDecay C₀ k t₁ := by
  unfold concDecay
  apply mul_lt_mul_of_pos_left _ hC
  exact exp_strictMono (by nlinarith)

-- ============================================================
-- Theorem 6: Higher elimination rate → lower concentration
-- ============================================================

/-- At the same time point, a higher elimination rate yields lower
    concentration. Clinical implication: during circadian CL_max phase,
    drug levels fall faster. -/
theorem concDecay_mono_rate (C₀ k₁ k₂ Δt : ℝ)
    (hC : C₀ > 0) (hΔt : Δt > 0) (hk : k₁ < k₂) :
    concDecay C₀ k₂ Δt < concDecay C₀ k₁ Δt := by
  unfold concDecay
  apply mul_lt_mul_of_pos_left _ hC
  exact exp_strictMono (by nlinarith)

-- ============================================================
-- Theorem 7: AUC is dose-proportional (linearity of PK)
-- ============================================================

/-- Doubling the dose exactly doubles the AUC — the defining property
    of linear pharmacokinetics. This holds regardless of circadian variation
    as long as the system remains linear. -/
theorem aucLinearPK_proportional (Dose CL α : ℝ) (_hCL : CL ≠ 0) :
    aucLinearPK (α * Dose) CL = α * aucLinearPK Dose CL := by
  unfold aucLinearPK
  rw [mul_div_assoc]

-- ============================================================
-- Theorem 8: Higher clearance → lower AUC (inverse relationship)
-- ============================================================

/-- AUC decreases as clearance increases — the fundamental inverse
    relationship between CL and drug exposure. Circadian CL_max
    periods contribute less to total AUC per unit time. -/
theorem aucLinearPK_decreasing (Dose CL₁ CL₂ : ℝ)
    (hD : Dose > 0) (hCL₁ : CL₁ > 0) (hCL₂ : CL₂ > 0)
    (hlt : CL₁ < CL₂) :
    aucLinearPK Dose CL₂ < aucLinearPK Dose CL₁ := by
  unfold aucLinearPK
  rw [div_lt_div_iff₀ hCL₂ hCL₁]
  nlinarith

-- ============================================================
-- Theorem 9: Trough = Peak × exponential decay factor
-- ============================================================

/-- The trough concentration at the end of a dosing interval equals
    the peak concentration multiplied by the decay factor e^{-kτ}.
    This decomposition is fundamental to dosing interval selection. -/
theorem troughConc_eq_peak_decay (Dose V k τ : ℝ) :
    troughConc Dose V k τ = peakConc Dose V * exp (-k * τ) := by
  unfold troughConc peakConc
  ring

-- ============================================================
-- Theorem 10: Trough is strictly below peak
-- ============================================================

/-- Trough concentration is always below peak when elimination is
    active (k > 0) over a positive dosing interval. -/
theorem troughConc_lt_peak (Dose V k τ : ℝ)
    (hD : Dose > 0) (hV : V > 0) (hk : k > 0) (hτ : τ > 0) :
    troughConc Dose V k τ < peakConc Dose V := by
  rw [troughConc_eq_peak_decay]
  have hpeak : peakConc Dose V > 0 := peakConc_pos Dose V hD hV
  have harg : -k * τ < 0 := by nlinarith
  have hexp_lt : exp (-k * τ) < exp 0 := exp_strictMono harg
  rw [exp_zero] at hexp_lt
  nlinarith [exp_pos (-k * τ)]

-- ============================================================
-- Theorem 11: AUC at CL_max ≤ AUC at mean CL ≤ AUC at CL_min
-- ============================================================

/-- For linear PK, the AUC computed at the maximum circadian CL is ≤
    the AUC at mean CL, which is ≤ the AUC at minimum CL. This bounds
    the range of instantaneous exposure rates across the circadian cycle.
    The true 24h-integrated AUC equals Dose/CL_mean (the middle value). -/
theorem auc_circadian_bounds (Dose CL_mean A : ℝ)
    (hD : Dose > 0) (hCL : CL_mean > 0)
    (hA_nn : 0 ≤ A) (hA_lt : A < 1) :
    aucLinearPK Dose (CL_mean * (1 + A)) ≤ aucLinearPK Dose CL_mean ∧
    aucLinearPK Dose CL_mean ≤ aucLinearPK Dose (CL_mean * (1 - A)) := by
  unfold aucLinearPK
  have hCL1A : CL_mean * (1 + A) > 0 := by positivity
  have hCL1mA : CL_mean * (1 - A) > 0 := by nlinarith
  constructor
  · -- Dose / (CL_mean * (1 + A)) ≤ Dose / CL_mean
    -- div_le_div_of_nonneg_left: 0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c
    -- here a=Dose, b=CL_mean*(1+A), c=CL_mean
    apply div_le_div_of_nonneg_left (le_of_lt hD) hCL
    exact le_mul_of_one_le_right (le_of_lt hCL) (by linarith)
  · -- Dose / CL_mean ≤ Dose / (CL_mean * (1 - A))
    -- here a=Dose, b=CL_mean, c=CL_mean*(1-A)
    apply div_le_div_of_nonneg_left (le_of_lt hD) hCL1mA
    exact mul_le_of_le_one_right (le_of_lt hCL) (by linarith)

-- ============================================================
-- Theorem 12: Exposure ratio is the reciprocal of clearance ratio
-- ============================================================

/-- The exposure ratio (AUC₁/AUC₂) equals the reciprocal of the
    clearance ratio (CL₂/CL₁). This means a patient in the circadian
    CL_max phase has exposureRatio = CL_min/CL_max < 1 relative to
    the CL_min phase — quantifying the chronotherapy dosing window. -/
theorem exposure_ratio_eq_auc_ratio (Dose CL₁ CL₂ : ℝ)
    (hCL₁ : CL₁ ≠ 0) (hCL₂ : CL₂ ≠ 0) (hD : Dose ≠ 0) :
    aucLinearPK Dose CL₁ / aucLinearPK Dose CL₂ = exposureRatio CL₁ CL₂ := by
  unfold aucLinearPK exposureRatio
  field_simp
