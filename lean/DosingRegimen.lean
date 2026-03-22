import Mathlib.Tactic

/-!
# Experiment 035: Dosing Regimen & Loading Dose

Formal verification of pharmacokinetic dosing strategies.

## Clinical Context
- Loading dose: rapidly achieve target concentration
  LD = Vd × C_target
- Maintenance dose: replace drug eliminated per interval
  MD = CL × C_target × τ  (τ = dosing interval)
- Steady state: accumulation factor = 1/(1 - e^(-ke×τ))
- Time to steady state ≈ 4-5 half-lives
- Without loading dose, takes ~5 half-lives to reach therapeutic level
- Bolus + infusion: LD as bolus, then maintenance infusion rate = CL × C_target

## Model
  Loading dose: LD = Vd × Css
  Maintenance rate: R = CL × Css
  Accumulation factor: AF = 1/(1 - e^(-ke×τ))
  Half-life: t½ = ln(2)/ke
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Loading dose to achieve target concentration -/
noncomputable def loadingDose (Vd Css : ℝ) : ℝ := Vd * Css

/-- Maintenance infusion rate -/
noncomputable def maintenanceRate (CL Css : ℝ) : ℝ := CL * Css

/-- Amount remaining after one elimination half-life -/
noncomputable def afterHalfLife (A₀ : ℝ) : ℝ := A₀ / 2

/-- Fraction remaining after n half-lives -/
noncomputable def fractionRemaining (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

/-- Accumulation ratio for repeated dosing at interval τ -/
noncomputable def accumRatio (ke tau : ℝ) : ℝ :=
  1 / (1 - Real.exp (-ke * tau))

-- ============================================================
-- Theorem 1: Loading dose is proportional to Vd
-- ============================================================

theorem ld_proportional_vd (Vd₁ Vd₂ Css : ℝ)
    (hCss : Css > 0) (h : Vd₁ < Vd₂) :
    loadingDose Vd₁ Css < loadingDose Vd₂ Css := by
  unfold loadingDose
  exact mul_lt_mul_of_pos_right h hCss

-- ============================================================
-- Theorem 2: Loading dose is proportional to target
-- ============================================================

theorem ld_proportional_target (Vd Css₁ Css₂ : ℝ)
    (hVd : Vd > 0) (h : Css₁ < Css₂) :
    loadingDose Vd Css₁ < loadingDose Vd Css₂ := by
  unfold loadingDose
  exact mul_lt_mul_of_pos_left h hVd

-- ============================================================
-- Theorem 3: Maintenance rate scales with clearance
-- ============================================================

theorem mr_proportional_cl (CL₁ CL₂ Css : ℝ)
    (hCss : Css > 0) (h : CL₁ < CL₂) :
    maintenanceRate CL₁ Css < maintenanceRate CL₂ Css := by
  unfold maintenanceRate
  exact mul_lt_mul_of_pos_right h hCss

-- ============================================================
-- Theorem 4: Half-life halves the amount
-- ============================================================

theorem halflife_halves (A₀ : ℝ) (hA : A₀ > 0) :
    afterHalfLife A₀ = A₀ / 2 := by
  rfl

-- ============================================================
-- Theorem 5: After n half-lives, fraction remaining is (1/2)^n
-- ============================================================

theorem fraction_decreases (n : ℕ) (hn : n ≥ 1) :
    fractionRemaining n ≤ 1 / 2 := by
  unfold fractionRemaining
  have h2 : (1 / 2 : ℝ) > 0 := by norm_num
  have h2le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 := by
        exact pow_le_pow_of_le_one (le_of_lt h2) h2le hn
    _ = 1 / 2 := by ring

-- ============================================================
-- Theorem 6: Fraction remaining is always positive
-- ============================================================

theorem fraction_pos (n : ℕ) : fractionRemaining n > 0 := by
  unfold fractionRemaining
  positivity

-- ============================================================
-- Theorem 7: Fraction remaining is ≤ 1
-- ============================================================

theorem fraction_le_one (n : ℕ) : fractionRemaining n ≤ 1 := by
  unfold fractionRemaining
  exact pow_le_one₀ (by norm_num) (by norm_num)

-- ============================================================
-- Theorem 8: Loading dose = Maintenance rate × Vd/CL
-- ============================================================

theorem ld_mr_relationship (Vd CL Css : ℝ) (hCL : CL ≠ 0) :
    loadingDose Vd Css = maintenanceRate CL Css * (Vd / CL) := by
  unfold loadingDose maintenanceRate
  field_simp

-- ============================================================
-- Theorem 9: Zero clearance → zero maintenance needed
-- ============================================================

theorem zero_cl_zero_maintenance (Css : ℝ) :
    maintenanceRate 0 Css = 0 := by
  unfold maintenanceRate; ring

-- ============================================================
-- Theorem 10: More half-lives → less drug remaining
-- ============================================================

theorem more_halflives_less_drug (n m : ℕ) (h : n < m) :
    fractionRemaining m < fractionRemaining n := by
  unfold fractionRemaining
  have : (1/2:ℝ) ^ m = (1/2:ℝ) ^ n * (1/2:ℝ) ^ (m - n) := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  have hpow_pos : (1/2:ℝ) ^ n > 0 := by positivity
  have hk : m - n ≥ 1 := by omega
  have hpow_lt : (1/2:ℝ) ^ (m - n) < 1 := by
    apply pow_lt_one₀ (by norm_num) (by norm_num)
    omega
  nlinarith
