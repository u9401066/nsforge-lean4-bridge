import Mathlib.Tactic

/-!
# Experiment 027: Age-Dependent Pharmacology

Formal verification of age effects on pharmacokinetics.

## Clinical Context
- Neonates: immature hepatic enzymes, higher V/kg, lower CL/kg
- Children: relatively larger liver/body ratio → higher CL/kg
- Elderly: reduced cardiac output, hepatic blood flow, lean mass
- Age affects: clearance, volumes, sensitivity (pharmacodynamics)

## ⚠️ Clinical Caveat (project team review 2026-03-22)
The `neonatal_zero_cl` theorem (age=0 → CL=0) is a mathematical artifact
of the linear ramp maturation function, NOT biological reality. Neonatal
clearance is very low but never zero — newborns DO metabolize drugs.
A sigmoid maturation function (as used in Eleveld, Exp 011) is more accurate:
  maturation(PMA) = PMA^Hill / (PMA^Hill + TM50^Hill)
This gives maturation(0) = 0 mathematically but maturation(term neonate) ≈ 0.3-0.5.
The linear ramp here is a teaching simplification.

## Model
  CL(age) = CL_adult × maturation(age) × aging(age)
  maturation = sigmoid (neonatal enzyme development)
  aging = linear decline after peak age
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Age-dependent PK parameters -/
structure AgePKParams where
  CL_adult : ℝ      -- Peak adult clearance
  age_peak : ℝ       -- Age of peak clearance (~ 20-30 years)
  age_mature : ℝ     -- Age of full maturation (~ 2-5 years)
  decline_rate : ℝ   -- Clearance decline per year after peak
  hCL : CL_adult > 0
  hPeak : age_peak > 0
  hMature : age_mature > 0
  hDecline : decline_rate > 0
  hPeakGtMature : age_peak > age_mature

/-- Maturation function: 0→1 sigmoid approximated as linear ramp -/
noncomputable def maturation (age age_mature : ℝ) : ℝ :=
  min (age / age_mature) 1

/-- Aging decline: 1 → decreasing after peak age -/
noncomputable def agingFactor (age age_peak decline_rate : ℝ) : ℝ :=
  max (1 - decline_rate * max (age - age_peak) 0) 0

/-- Age-adjusted clearance -/
noncomputable def ageClearance (p : AgePKParams) (age : ℝ) : ℝ :=
  p.CL_adult * maturation age p.age_mature * agingFactor age p.age_peak p.decline_rate

-- ============================================================
-- Theorem 1: Maturation is non-negative
-- ============================================================

theorem maturation_nonneg (age age_mature : ℝ) (ha : age ≥ 0) (hm : age_mature > 0) :
    maturation age age_mature ≥ 0 := by
  unfold maturation
  exact le_min (div_nonneg ha (le_of_lt hm)) zero_le_one

-- ============================================================
-- Theorem 2: Maturation ≤ 1
-- ============================================================

theorem maturation_le_one (age age_mature : ℝ) :
    maturation age age_mature ≤ 1 := by
  unfold maturation
  exact min_le_right _ _

-- ============================================================
-- Theorem 3: Full maturation after age_mature
-- ============================================================

theorem mature_after_threshold (age age_mature : ℝ) (hm : age_mature > 0) (h : age ≥ age_mature) :
    maturation age age_mature = 1 := by
  unfold maturation
  rw [min_eq_right]
  exact le_div_iff₀ hm |>.mpr (by linarith)

-- ============================================================
-- Theorem 4: Aging factor is non-negative
-- ============================================================

theorem aging_nonneg (age age_peak decline_rate : ℝ) :
    agingFactor age age_peak decline_rate ≥ 0 := by
  unfold agingFactor
  exact le_max_right _ _

-- ============================================================
-- Theorem 5: No aging decline before peak age
-- ============================================================

theorem no_decline_before_peak (age age_peak decline_rate : ℝ) (h : age ≤ age_peak) :
    agingFactor age age_peak decline_rate = 1 := by
  unfold agingFactor
  have : max (age - age_peak) 0 = 0 := max_eq_right (by linarith)
  simp [this]

-- ============================================================
-- Theorem 6: At birth (age=0), maturation = 0
-- ============================================================

theorem birth_zero_maturation (age_mature : ℝ) (hm : age_mature > 0) :
    maturation 0 age_mature = 0 := by
  unfold maturation
  simp [zero_div]

-- ============================================================
-- Theorem 7: Age clearance is non-negative
-- ============================================================

theorem age_cl_nonneg (p : AgePKParams) (age : ℝ) (ha : age ≥ 0) :
    ageClearance p age ≥ 0 := by
  unfold ageClearance
  apply mul_nonneg
  apply mul_nonneg
  · exact le_of_lt p.hCL
  · exact maturation_nonneg age p.age_mature ha (p.hMature)
  · exact aging_nonneg age p.age_peak p.decline_rate

-- ============================================================
-- Theorem 8: At peak adult age, clearance = CL_adult
-- ============================================================

theorem peak_clearance (p : AgePKParams) :
    ageClearance p p.age_peak = p.CL_adult := by
  unfold ageClearance
  rw [mature_after_threshold p.age_peak p.age_mature p.hMature (le_of_lt p.hPeakGtMature)]
  rw [no_decline_before_peak p.age_peak p.age_peak p.decline_rate (le_refl _)]
  ring

-- ============================================================
-- Theorem 9: Neonatal clearance is zero (age=0)
-- ============================================================

theorem neonatal_zero_cl (p : AgePKParams) :
    ageClearance p 0 = 0 := by
  unfold ageClearance
  rw [birth_zero_maturation p.age_mature p.hMature]
  ring

-- ============================================================
-- Theorem 10: Clearance bounded above by CL_adult
-- ============================================================

theorem cl_bounded_by_adult (p : AgePKParams) (age : ℝ) (ha : age ≥ 0) :
    ageClearance p age ≤ p.CL_adult := by
  unfold ageClearance
  have hm := maturation_le_one age p.age_mature
  have hm0 := maturation_nonneg age p.age_mature ha p.hMature
  have ha0 := aging_nonneg age p.age_peak p.decline_rate
  have ha1 : agingFactor age p.age_peak p.decline_rate ≤ 1 := by
    unfold agingFactor
    exact max_le (by linarith [mul_nonneg (le_of_lt p.hDecline) (le_max_right (age - p.age_peak) 0)]) zero_le_one
  have h1 : p.CL_adult * maturation age p.age_mature ≤ p.CL_adult * 1 :=
    mul_le_mul_of_nonneg_left hm (le_of_lt p.hCL)
  have h2 : p.CL_adult * maturation age p.age_mature * agingFactor age p.age_peak p.decline_rate
      ≤ p.CL_adult * maturation age p.age_mature * 1 :=
    mul_le_mul_of_nonneg_left ha1 (mul_nonneg (le_of_lt p.hCL) hm0)
  linarith
