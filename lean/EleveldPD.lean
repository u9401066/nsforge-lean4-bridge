import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Experiment 020: Eleveld Pharmacodynamic (BIS) Model

Formal verification of the Eleveld PD model for propofol-BIS relationship.

## Clinical Context
- BIS (Bispectral Index): 0-100 scale of anesthetic depth
- Eleveld model: age-dependent C50 and dual-gamma Hill function
- Source: Eleveld DJ et al. Br J Anaesth 2018;120(5):942-959

## Key features
1. C50p = 3.08 × exp(-0.00635 × (age - 35)) — elderly are more sensitive
2. Dual gamma: γ₁ = 1.89 (low effect), γ₂ = 1.47 (high effect, Ce > C50)
3. E0 = Emax = 93.0
4. Delay = 15 + exp(0.0517 × age) — longer BIS delay in elderly
-/

-- ============================================================
-- Part 1: Age-Dependent C50 (Propofol Sensitivity)
-- ============================================================

/-- Eleveld C50 for propofol: 3.08 × exp(-0.00635 × (age - 35)) -/
noncomputable def eleveldC50 (age : ℝ) : ℝ :=
  3.08 * Real.exp (-0.00635 * (age - 35))

/-- Theorem 1: C50 is always positive -/
theorem eleveldC50_pos (age : ℝ) : eleveldC50 age > 0 := by
  unfold eleveldC50
  exact mul_pos (by norm_num : (3.08 : ℝ) > 0) (Real.exp_pos _)

/-- Theorem 2: C50 decreases with age (elderly more sensitive) -/
theorem eleveldC50_decreasing (age₁ age₂ : ℝ) (h : age₁ < age₂) :
    eleveldC50 age₂ < eleveldC50 age₁ := by
  unfold eleveldC50
  apply mul_lt_mul_of_pos_left _ (by norm_num : (3.08 : ℝ) > 0)
  exact Real.exp_strictMono (by nlinarith)

/-- Theorem 3: C50 at reference age 35 = 3.08 μg/mL -/
theorem eleveldC50_at_35 : eleveldC50 35 = 3.08 := by
  unfold eleveldC50; simp [Real.exp_zero]

/-- Theorem 4: C50 ratio = exp(-0.00635 × Δage) -/
theorem eleveldC50_ratio (age₁ age₂ : ℝ) :
    eleveldC50 age₂ / eleveldC50 age₁ =
    Real.exp (-0.00635 * (age₂ - age₁)) := by
  unfold eleveldC50
  have h2 : (3.08 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_mul_left _ _ h2, ← Real.exp_sub]
  ring_nf

-- ============================================================
-- Part 2: Age-Dependent BIS Delay
-- ============================================================

/-- Eleveld BIS delay: 15 + exp(0.0517 × age) seconds -/
noncomputable def eleveldDelay (age : ℝ) : ℝ :=
  15 + Real.exp (0.0517 * age)

/-- Theorem 5: Delay is always > 15 seconds -/
theorem eleveldDelay_gt_15 (age : ℝ) : eleveldDelay age > 15 := by
  unfold eleveldDelay; linarith [Real.exp_pos (0.0517 * age)]

/-- Theorem 6: Delay is always positive -/
theorem eleveldDelay_pos (age : ℝ) : eleveldDelay age > 0 := by
  linarith [eleveldDelay_gt_15 age]

/-- Theorem 7: Delay increases with age (elderly have longer BIS lag) -/
theorem eleveldDelay_increasing (age₁ age₂ : ℝ) (h : age₁ < age₂) :
    eleveldDelay age₁ < eleveldDelay age₂ := by
  unfold eleveldDelay
  linarith [Real.exp_strictMono (show 0.0517 * age₁ < 0.0517 * age₂ by nlinarith)]

/-- Theorem 8: Delay exp component ratio -/
theorem eleveldDelay_exp_ratio (age₁ age₂ : ℝ) :
    Real.exp (0.0517 * age₂) / Real.exp (0.0517 * age₁) =
    Real.exp (0.0517 * (age₂ - age₁)) := by
  rw [← Real.exp_sub]; ring_nf

-- ============================================================
-- Part 3: Hill Sigmoid (ℕ exponent for clean proofs)
-- ============================================================

/-- Hill sigmoid BIS model -/
noncomputable def hillBIS (E₀ Emax C50 : ℝ) (γ : ℕ) (Ce : ℝ) : ℝ :=
  let term := (Ce / C50) ^ γ
  E₀ - Emax * (term / (term + 1))

/-- Theorem 9: BIS at Ce = 0 equals E₀ (awake baseline) -/
theorem hill_bis_at_zero (E₀ Emax C50 : ℝ) (γ : ℕ) (hγ : γ ≥ 1) :
    hillBIS E₀ Emax C50 γ 0 = E₀ := by
  unfold hillBIS
  have hγ_ne : γ ≠ 0 := by omega
  simp [zero_div, zero_pow hγ_ne, mul_zero, sub_zero]

/-- Theorem 10: BIS at Ce = C50 equals E₀ - Emax/2 -/
theorem hill_bis_at_C50 (E₀ Emax C50 : ℝ) (γ : ℕ) (hC50 : C50 > 0) (_ : γ ≥ 1) :
    hillBIS E₀ Emax C50 γ C50 = E₀ - Emax / 2 := by
  unfold hillBIS
  rw [div_self (ne_of_gt hC50), one_pow]
  ring

/-- Theorem 11: Hill fractional effect at Ce = 0 is zero -/
theorem hill_frac_at_zero (C50 : ℝ) (γ : ℕ) (hγ : γ ≥ 1) :
    (0 / C50) ^ γ / ((0 / C50) ^ γ + 1) = (0 : ℝ) := by
  have hγ_ne : γ ≠ 0 := by omega
  simp [zero_div, zero_pow hγ_ne]

/-- Theorem 12: Higher Ce → higher fractional effect (monotonicity) -/
theorem hill_frac_mono (C50 : ℝ) (γ : ℕ) (Ce₁ Ce₂ : ℝ)
    (hC50 : C50 > 0) (hγ : γ ≥ 1)
    (hCe₁ : Ce₁ ≥ 0) (hCe₂ : Ce₂ ≥ 0) (h : Ce₁ < Ce₂) :
    (Ce₁ / C50) ^ γ / ((Ce₁ / C50) ^ γ + 1) <
    (Ce₂ / C50) ^ γ / ((Ce₂ / C50) ^ γ + 1) := by
  have hu₁ : Ce₁ / C50 ≥ 0 := div_nonneg hCe₁ (le_of_lt hC50)
  have hu₂ : Ce₂ / C50 ≥ 0 := div_nonneg hCe₂ (le_of_lt hC50)
  have hγ_ne : γ ≠ 0 := by omega
  have hpow_lt : (Ce₁ / C50) ^ γ < (Ce₂ / C50) ^ γ :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right h hC50) hu₁ hγ_ne
  have hd₁ : (Ce₁ / C50) ^ γ + 1 > 0 := by positivity
  have hd₂ : (Ce₂ / C50) ^ γ + 1 > 0 := by positivity
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith [pow_nonneg hu₁ γ, pow_nonneg hu₂ γ]

/-- Theorem 13: Lower C50 → higher effect at same Ce (elderly sensitivity) -/
theorem lower_C50_deeper (Ce C50₁ C50₂ : ℝ) (γ : ℕ)
    (hCe : Ce > 0) (hC50₁ : C50₁ > 0) (hC50₂ : C50₂ > 0)
    (hγ : γ ≥ 1) (h : C50₂ < C50₁) :
    (Ce / C50₁) ^ γ / ((Ce / C50₁) ^ γ + 1) <
    (Ce / C50₂) ^ γ / ((Ce / C50₂) ^ γ + 1) := by
  have hu_lt : Ce / C50₁ < Ce / C50₂ :=
    div_lt_div_of_pos_left hCe hC50₂ h
  have hu₁ : Ce / C50₁ ≥ 0 := div_nonneg (le_of_lt hCe) (le_of_lt hC50₁)
  have hu₂ : Ce / C50₂ ≥ 0 := div_nonneg (le_of_lt hCe) (le_of_lt hC50₂)
  have hγ_ne : γ ≠ 0 := by omega
  have hpow_lt : (Ce / C50₁) ^ γ < (Ce / C50₂) ^ γ :=
    pow_lt_pow_left₀ hu_lt hu₁ hγ_ne
  have hd₁ : (Ce / C50₁) ^ γ + 1 > 0 := by positivity
  have hd₂ : (Ce / C50₂) ^ γ + 1 > 0 := by positivity
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith [pow_nonneg hu₁ γ, pow_nonneg hu₂ γ]

-- ============================================================
-- Part 4: Combined Age-Sensitivity Theorem
-- ============================================================

/-- Theorem 14: Elderly patients have deeper anesthesia at same Ce
    Clinical cornerstone: age-adjusted dosing is essential -/
theorem elderly_deeper_anesthesia (age₁ age₂ Ce : ℝ) (γ : ℕ)
    (hage : age₁ < age₂) (hCe : Ce > 0) (hγ : γ ≥ 1) :
    (Ce / eleveldC50 age₁) ^ γ / ((Ce / eleveldC50 age₁) ^ γ + 1) <
    (Ce / eleveldC50 age₂) ^ γ / ((Ce / eleveldC50 age₂) ^ γ + 1) :=
  lower_C50_deeper Ce (eleveldC50 age₁) (eleveldC50 age₂) γ
    hCe (eleveldC50_pos age₁) (eleveldC50_pos age₂) hγ
    (eleveldC50_decreasing age₁ age₂ hage)

-- ============================================================
-- Part 5: Dual-Gamma Properties
-- ============================================================

/-- Theorem 15: With γ₂ < γ₁ and u > 1, sigmoid is shallower
    Clinical: BIS less responsive at deep anesthesia (protective) -/
theorem dual_gamma_shallower (u : ℝ) (γ₁ γ₂ : ℕ)
    (hu : u > 1) (hγ_lt : γ₂ < γ₁) (_ : γ₂ ≥ 1) :
    u ^ γ₂ / (u ^ γ₂ + 1) < u ^ γ₁ / (u ^ γ₁ + 1) := by
  have hu_pos : u > 0 := by linarith
  have hpow_lt : u ^ γ₂ < u ^ γ₁ := by
    exact pow_lt_pow_right₀ hu hγ_lt
  have hd₁ : u ^ γ₁ + 1 > 0 := by positivity
  have hd₂ : u ^ γ₂ + 1 > 0 := by positivity
  rw [div_lt_div_iff₀ hd₂ hd₁]
  nlinarith [pow_pos hu_pos γ₁, pow_pos hu_pos γ₂]

-- ============================================================
-- Part 6: BIS Smoothing (Exponential Moving Average)
-- ============================================================

/-- BIS smoothing: bis_new = (1 - α) × bis_old + α × bis_raw -/
noncomputable def bisSmooth (α bis_old bis_raw : ℝ) : ℝ :=
  (1 - α) * bis_old + α * bis_raw

/-- Theorem 16: Smoothed BIS between old and raw (rising) -/
theorem bisSmooth_between (α bis_old bis_raw : ℝ)
    (hα_pos : α > 0) (hα_lt : α < 1) (h : bis_old ≤ bis_raw) :
    bis_old ≤ bisSmooth α bis_old bis_raw ∧
    bisSmooth α bis_old bis_raw ≤ bis_raw := by
  unfold bisSmooth; constructor <;> nlinarith

/-- Theorem 17: Smoothed BIS between old and raw (falling) -/
theorem bisSmooth_between_rev (α bis_old bis_raw : ℝ)
    (hα_pos : α > 0) (hα_lt : α < 1) (h : bis_raw ≤ bis_old) :
    bis_raw ≤ bisSmooth α bis_old bis_raw ∧
    bisSmooth α bis_old bis_raw ≤ bis_old := by
  unfold bisSmooth; constructor <;> nlinarith

/-- Theorem 18: Smoothing fixed point -/
theorem bisSmooth_fixed (α bis : ℝ) : bisSmooth α bis bis = bis := by
  unfold bisSmooth; ring

/-- Theorem 19: Smaller α → more smoothing -/
theorem bisSmooth_alpha_mono (α₁ α₂ bis_old bis_raw : ℝ)
    (hα_lt : α₁ < α₂) (h : bis_raw > bis_old) :
    bisSmooth α₁ bis_old bis_raw < bisSmooth α₂ bis_old bis_raw := by
  unfold bisSmooth; nlinarith

-- ============================================================
-- Part 7: BIS Bounds (Safety Guarantees)
-- ============================================================

/-- Theorem 20: BIS is always positive when E₀ = Emax -/
theorem bis_always_positive (E₀ Ce C50 : ℝ) (γ : ℕ)
    (hE₀ : E₀ > 0) (hCe : Ce ≥ 0) (hC50 : C50 > 0) (_ : γ ≥ 1) :
    hillBIS E₀ E₀ C50 γ Ce > 0 := by
  unfold hillBIS
  have hu : Ce / C50 ≥ 0 := div_nonneg hCe (le_of_lt hC50)
  have hpow : (Ce / C50) ^ γ ≥ 0 := pow_nonneg hu γ
  have hdenom : (Ce / C50) ^ γ + 1 > 0 := by linarith
  have hfrac_lt_1 : (Ce / C50) ^ γ / ((Ce / C50) ^ γ + 1) < 1 := by
    rw [div_lt_one hdenom]; linarith
  nlinarith

/-- Theorem 21: BIS never exceeds E₀ -/
theorem bis_le_E0 (E₀ Emax Ce C50 : ℝ) (γ : ℕ)
    (hEmax : Emax > 0) (hCe : Ce ≥ 0) (hC50 : C50 > 0) :
    hillBIS E₀ Emax C50 γ Ce ≤ E₀ := by
  unfold hillBIS
  have hu : Ce / C50 ≥ 0 := div_nonneg hCe (le_of_lt hC50)
  have hpow : (Ce / C50) ^ γ ≥ 0 := pow_nonneg hu γ
  have hdenom : (Ce / C50) ^ γ + 1 > 0 := by linarith
  have hfrac : (Ce / C50) ^ γ / ((Ce / C50) ^ γ + 1) ≥ 0 :=
    div_nonneg hpow (le_of_lt hdenom)
  nlinarith
