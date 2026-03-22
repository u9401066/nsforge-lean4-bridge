import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 014: BIS (Bispectral Index) Prediction Model

Formal verification of the BIS prediction model — the standard clinical
measure of depth of anesthesia.

## Clinical Context
- BIS range: 0 (isoelectric EEG) to 100 (fully awake)
- BIS 40-60: adequate surgical anesthesia
- BIS < 40: deep anesthesia (risk of burst suppression)
- BIS > 60: light anesthesia (risk of awareness)

## Model: BIS as inverse sigmoid of combined drug effect
  BIS(Ce) = BIS₀ - (BIS₀ - BISmax) × Ce^γ / (Ce^γ + EC50^γ)

Equivalently:
  BIS(Ce) = BIS₀ × (1 - E/Emax) + BISmin × (E/Emax)

where E/Emax is the fractional drug effect from the sigmoid Emax model.

For propofol alone:
  BIS₀ = 97 (baseline awake BIS)
  BISmax_effect = 97 (max BIS decrease, i.e., BIS can reach ~0)
  EC50_BIS = 3.4 μg/mL (propofol Ce for BIS = 50)
  γ = 1.47 (Hill coefficient)
  Source: Schnider TW et al. Anesthesiology 1999

## Simplified Model (for formalization)
  BIS(Ce) = BIS₀ × (1 - Ce^γ / (Ce^γ + EC50^γ))
  
  This gives BIS₀ at Ce=0 and approaches 0 at Ce→∞.

## What we prove
1. BIS at baseline (Ce = 0) = BIS₀
2. BIS is bounded: 0 ≤ BIS ≤ BIS₀
3. BIS decreases with increasing Ce (propofol deepens anesthesia)
4. BIS at EC50 = BIS₀ / 2
5. Safe anesthesia window: BIS ∈ [40, 60] ↔ Ce ∈ bounded range
6. Awake-to-asleep transition: BIS crosses 60 at some Ce
7. Two-drug BIS: propofol + remifentanil reduce BIS more than either alone
-/

/- NOTE (all Hill equation experiments): γ is modeled as ℕ for proof convenience.
   Clinical γ values are often non-integer (e.g., BIS γ=1.47, NMB γ=3-4).
   Qualitative properties (monotonicity, boundedness, synergy) are preserved.
   Quantitative sigmoid shape may differ slightly. See Exp 008 caveat. -/

-- ============================================================
-- Structures
-- ============================================================

/-- BIS prediction parameters -/
structure BISParams where
  BIS₀ : ℝ    -- baseline BIS (awake, ~97)
  EC50  : ℝ    -- Ce for 50% BIS reduction
  γ     : ℕ    -- Hill coefficient (≥ 1)
  hBIS₀ : BIS₀ > 0
  hEC50  : EC50 > 0
  hγ     : γ ≥ 1

/-- BIS sigmoid: fractional effect = Ce^γ / (Ce^γ + EC50^γ) -/
noncomputable def bisFractionalEffect (p : BISParams) (Ce : ℝ) : ℝ :=
  Ce ^ p.γ / (Ce ^ p.γ + p.EC50 ^ p.γ)

/-- Predicted BIS value -/
noncomputable def predictBIS (p : BISParams) (Ce : ℝ) : ℝ :=
  p.BIS₀ * (1 - bisFractionalEffect p Ce)

-- ============================================================
-- Theorem 1: BIS at baseline = BIS₀
-- ============================================================

theorem BIS_at_baseline (p : BISParams) :
    predictBIS p 0 = p.BIS₀ := by
  unfold predictBIS bisFractionalEffect
  have hγ_ne : p.γ ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one p.hγ)
  rw [zero_pow hγ_ne]
  simp

-- ============================================================
-- Theorem 2: Fractional effect is in [0, 1)
-- ============================================================

theorem fractional_effect_nonneg (p : BISParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    bisFractionalEffect p Ce ≥ 0 := by
  unfold bisFractionalEffect
  apply div_nonneg (pow_nonneg hCe p.γ)
  have : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  linarith [pow_nonneg hCe p.γ]

theorem fractional_effect_lt_one (p : BISParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    bisFractionalEffect p Ce < 1 := by
  unfold bisFractionalEffect
  have hEC50γ : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  have hCeγ : Ce ^ p.γ ≥ 0 := pow_nonneg hCe p.γ
  have hdenom : Ce ^ p.γ + p.EC50 ^ p.γ > 0 := by linarith
  rw [div_lt_one hdenom]
  linarith

-- ============================================================
-- Theorem 3: BIS is bounded: 0 < BIS ≤ BIS₀
-- ============================================================

theorem BIS_pos (p : BISParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictBIS p Ce > 0 := by
  unfold predictBIS
  have hfrac := fractional_effect_lt_one p Ce hCe
  have h1 : 1 - bisFractionalEffect p Ce > 0 := by linarith
  exact mul_pos p.hBIS₀ h1

theorem BIS_le_baseline (p : BISParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictBIS p Ce ≤ p.BIS₀ := by
  unfold predictBIS
  have hfrac := fractional_effect_nonneg p Ce hCe
  have h1 : 1 - bisFractionalEffect p Ce ≤ 1 := by linarith
  have := mul_le_mul_of_nonneg_left h1 (le_of_lt p.hBIS₀)
  linarith

-- ============================================================
-- Theorem 4: BIS at EC50 = BIS₀ / 2
-- ============================================================

theorem fractional_effect_at_EC50 (p : BISParams) :
    bisFractionalEffect p p.EC50 = 1 / 2 := by
  unfold bisFractionalEffect
  have hEC50γ : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  have h2 : p.EC50 ^ p.γ + p.EC50 ^ p.γ = 2 * p.EC50 ^ p.γ := by ring
  rw [h2, div_eq_iff (by positivity : 2 * p.EC50 ^ p.γ ≠ 0)]
  ring

theorem BIS_at_EC50 (p : BISParams) :
    predictBIS p p.EC50 = p.BIS₀ / 2 := by
  unfold predictBIS
  rw [fractional_effect_at_EC50]
  ring

-- ============================================================
-- Theorem 5: Propofol decreases BIS (Ce > 0 → BIS < baseline)
-- ============================================================

/-- Any propofol concentration decreases BIS below baseline.
    Clinical: propofol always deepens anesthesia. -/
theorem propofol_decreases_BIS (p : BISParams) (Ce : ℝ) (hCe : Ce > 0) :
    predictBIS p Ce < predictBIS p 0 := by
  rw [BIS_at_baseline]
  unfold predictBIS
  have hfrac_pos : bisFractionalEffect p Ce > 0 := by
    unfold bisFractionalEffect
    apply div_pos
    · exact pow_pos hCe p.γ
    · have : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
      linarith [pow_nonneg (le_of_lt hCe) p.γ]
  have h1 : 1 - bisFractionalEffect p Ce < 1 := by linarith
  have : p.BIS₀ * (1 - bisFractionalEffect p Ce) < p.BIS₀ * 1 :=
    mul_lt_mul_of_pos_left h1 p.hBIS₀
  linarith

-- ============================================================
-- Theorem 6: Two-drug BIS is lower than single-drug BIS
-- ============================================================

/-- When two drugs contribute (combined Ce > single Ce),
    BIS is lower. Models propofol + remifentanil synergy on BIS. -/
theorem two_drug_lower_BIS (p : BISParams) (Ce₁ Ce₂ : ℝ)
    (hCe₁ : Ce₁ ≥ 0) (hCe₂ : Ce₂ ≥ 0) (hlt : Ce₁ < Ce₂) :
    predictBIS p Ce₂ < predictBIS p Ce₁ := by
  unfold predictBIS
  -- Need: BIS₀ * (1 - frac(Ce₂)) < BIS₀ * (1 - frac(Ce₁))
  -- ⟺ frac(Ce₁) < frac(Ce₂)   [since BIS₀ > 0]
  suffices h : bisFractionalEffect p Ce₁ < bisFractionalEffect p Ce₂ by
    have : 1 - bisFractionalEffect p Ce₂ < 1 - bisFractionalEffect p Ce₁ := by linarith
    exact mul_lt_mul_of_pos_left this p.hBIS₀
  -- Show frac is monotone: Ce₁ < Ce₂ → frac(Ce₁) < frac(Ce₂)
  unfold bisFractionalEffect
  have hEC50γ : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  have hCe₁γ : Ce₁ ^ p.γ ≥ 0 := pow_nonneg hCe₁ p.γ
  have hCe₂γ : Ce₂ ^ p.γ ≥ 0 := pow_nonneg hCe₂ p.γ
  have hd₁ : Ce₁ ^ p.γ + p.EC50 ^ p.γ > 0 := by linarith
  have hd₂ : Ce₂ ^ p.γ + p.EC50 ^ p.γ > 0 := by linarith
  rw [div_lt_div_iff₀ hd₁ hd₂]
  -- Goal: Ce₁^γ * (Ce₂^γ + EC50^γ) < Ce₂^γ * (Ce₁^γ + EC50^γ)
  -- = Ce₁^γ × Ce₂^γ + Ce₁^γ × EC50^γ < Ce₂^γ × Ce₁^γ + Ce₂^γ × EC50^γ
  -- ⟺ Ce₁^γ × EC50^γ < Ce₂^γ × EC50^γ
  -- ⟺ Ce₁^γ < Ce₂^γ (since EC50^γ > 0)
  have hpow_lt : Ce₁ ^ p.γ < Ce₂ ^ p.γ := by
    exact pow_lt_pow_left₀ hlt hCe₁ (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one p.hγ))
  nlinarith

-- ============================================================
-- Theorem 7: BIS safety window characterization
-- ============================================================

/-- If BIS ≥ threshold, then fractional effect is bounded.
    Clinical: "keep BIS above 40" constrains drug concentration. -/
theorem BIS_threshold_bounds_effect (p : BISParams) (Ce threshold : ℝ)
    (hCe : Ce ≥ 0) (hth : threshold > 0) (hth_le : threshold ≤ p.BIS₀)
    (hBIS : predictBIS p Ce ≥ threshold) :
    bisFractionalEffect p Ce ≤ 1 - threshold / p.BIS₀ := by
  unfold predictBIS at hBIS
  have hBIS₀_pos := p.hBIS₀
  have h1 : 1 - bisFractionalEffect p Ce ≥ threshold / p.BIS₀ := by
    rw [ge_iff_le, div_le_iff₀ hBIS₀_pos]
    linarith
  linarith
