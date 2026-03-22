import Mathlib.Tactic

/-!
# Experiment 025: Obesity & Body Composition Dosing Scalars

Formal verification of weight-based dosing adjustments for obese patients.

## Clinical Context
- Total body weight (TBW) overestimates drug distribution in obesity
- Lean body mass (LBM) better predicts PK volumes for lipophilic drugs
- Ideal body weight (IBW) for initial dosing of many agents
- Adjusted body weight (ABW) = IBW + correction × (TBW - IBW)
- BMI = TBW / height² determines obesity classification

## Key Equations
  IBW (Devine):
    Male:   IBW = 50 + 2.3 × (height_inches - 60)
    Female: IBW = 45.5 + 2.3 × (height_inches - 60)
  LBM (James) — NOT the same as IBW:
    Male:   LBM = 1.1 × weight - 128 × (weight/height)²
    Female: LBM = 1.07 × weight - 148 × (weight/height)²
  ABW = IBW + correction × (TBW - IBW)

## Per-Drug Correction Factors (clinical practice)
  Propofol induction: ABW (correction ≈ 0.4)
  Propofol maintenance: LBM or ABW
  Remifentanil: IBW (correction = 0)
  Rocuronium: IBW (correction = 0)
  Succinylcholine: TBW (correction = 1)

## ⚠️ Clinical Review Note (2026-03-22, project team review)
  Previous version incorrectly labeled James LBM formula as IBW.
  IBW uses the Devine formula (height-based), NOT James formula (weight-based).
  Corrected in this version.

## Safety Issue
Dosing propofol by TBW in morbidly obese patients → overdose!
Dosing rocuronium by IBW → adequate but not excessive blockade.

## References
- Devine BJ. Drug Intell Clin Pharm 1974;8:650-655.
- James WPT. Research on obesity. London: HMSO; 1976.
- Ingrande J, Lemmens HJM. Br J Anaesth 2010;105:i16-23.
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Body composition parameters -/
structure BodyComp where
  TBW : ℝ     -- Total body weight (kg)
  height : ℝ  -- Height (cm)
  IBW : ℝ     -- Ideal body weight (kg)
  hTBW : TBW > 0
  hHeight : height > 0
  hIBW : IBW > 0

/-- BMI calculation -/
noncomputable def bmi (weight height_m : ℝ) : ℝ := weight / (height_m ^ 2)

/-- Adjusted body weight with correction factor -/
noncomputable def adjustedBW (IBW TBW correction : ℝ) : ℝ :=
  IBW + correction * (TBW - IBW)

/-- Dose based on a weight scalar -/
noncomputable def weightBasedDose (dosePerKg weight : ℝ) : ℝ := dosePerKg * weight

-- ============================================================
-- Theorem 1: ABW is between IBW and TBW for obese patients
-- ============================================================

theorem abw_between_ibw_tbw (IBW TBW : ℝ) (_hIBW : IBW > 0)
    (hObese : TBW > IBW) (correction : ℝ) (hc₀ : correction ≥ 0) (hc₁ : correction ≤ 1) :
    IBW ≤ adjustedBW IBW TBW correction ∧ adjustedBW IBW TBW correction ≤ TBW := by
  unfold adjustedBW
  constructor
  · nlinarith
  · nlinarith

-- ============================================================
-- Theorem 2: ABW = IBW when correction = 0
-- ============================================================

theorem abw_zero_correction (IBW TBW : ℝ) :
    adjustedBW IBW TBW 0 = IBW := by
  unfold adjustedBW
  ring

-- ============================================================
-- Theorem 3: ABW = TBW when correction = 1
-- ============================================================

theorem abw_full_correction (IBW TBW : ℝ) :
    adjustedBW IBW TBW 1 = TBW := by
  unfold adjustedBW
  ring

-- ============================================================
-- Theorem 4: Standard ABW uses 0.4 correction (clinical standard)
-- ============================================================

theorem standard_abw_formula (IBW TBW : ℝ) :
    adjustedBW IBW TBW 0.4 = IBW + 0.4 * (TBW - IBW) := by
  unfold adjustedBW
  ring

-- ============================================================
-- Theorem 5: TBW dosing always exceeds IBW dosing
-- ============================================================

theorem tbw_dose_exceeds_ibw (dosePerKg : ℝ) (b : BodyComp)
    (hd : dosePerKg > 0) (hObese : b.TBW > b.IBW) :
    weightBasedDose dosePerKg b.TBW > weightBasedDose dosePerKg b.IBW := by
  unfold weightBasedDose
  exact mul_lt_mul_of_pos_left hObese hd

-- ============================================================
-- Theorem 6: Dose is proportional to weight
-- ============================================================

theorem dose_proportional (dosePerKg w₁ w₂ : ℝ)
    (hd : dosePerKg > 0) (hw : w₁ < w₂) :
    weightBasedDose dosePerKg w₁ < weightBasedDose dosePerKg w₂ := by
  unfold weightBasedDose
  exact mul_lt_mul_of_pos_left hw hd

-- ============================================================
-- Theorem 7: BMI is positive for positive weight and height
-- ============================================================

theorem bmi_pos (w h : ℝ) (hw : w > 0) (hh : h > 0) :
    bmi w h > 0 := by
  unfold bmi
  exact div_pos hw (pow_pos hh 2)

-- ============================================================
-- Theorem 8: Heavier person has higher BMI at same height
-- ============================================================

theorem heavier_higher_bmi (w₁ w₂ h : ℝ) (hh : h > 0) (hw : w₁ < w₂) :
    bmi w₁ h < bmi w₂ h := by
  unfold bmi
  exact div_lt_div_of_pos_right hw (pow_pos hh 2)

-- ============================================================
-- Theorem 9: Higher correction → higher ABW (monotonicity)
-- ============================================================

theorem higher_correction_higher_abw (IBW TBW c₁ c₂ : ℝ)
    (hObese : TBW > IBW) (hc : c₁ < c₂) :
    adjustedBW IBW TBW c₁ < adjustedBW IBW TBW c₂ := by
  unfold adjustedBW
  nlinarith

-- ============================================================
-- Theorem 10: ABW = IBW for non-obese (TBW = IBW)
-- ============================================================

theorem abw_nonobese (IBW correction : ℝ) :
    adjustedBW IBW IBW correction = IBW := by
  unfold adjustedBW
  ring

-- ============================================================
-- Devine IBW Formula (corrected per project team review 2026-03-22)
-- Previously this section incorrectly used James LBM as IBW.
-- ============================================================

/-- Devine IBW for males: 50 + 2.3 × (height_inches - 60) kg
    height_inches must be > 60 (5'0") for IBW > 50 -/
noncomputable def devineIBW_male (height_inches : ℝ) : ℝ :=
  50 + 2.3 * (height_inches - 60)

/-- Devine IBW for females: 45.5 + 2.3 × (height_inches - 60) kg -/
noncomputable def devineIBW_female (height_inches : ℝ) : ℝ :=
  45.5 + 2.3 * (height_inches - 60)

/-- Theorem 11: Male IBW positive for height > 60 inches (152 cm) -/
theorem devineIBW_male_pos (h : ℝ) (hh : h ≥ 60) :
    devineIBW_male h > 0 := by
  unfold devineIBW_male; nlinarith

/-- Theorem 12: Female IBW positive for height > 60 inches -/
theorem devineIBW_female_pos (h : ℝ) (hh : h ≥ 60) :
    devineIBW_female h > 0 := by
  unfold devineIBW_female; nlinarith

/-- Theorem 13: IBW increases with height (both sexes) -/
theorem devineIBW_increasing (h₁ h₂ : ℝ) (hlt : h₁ < h₂) :
    devineIBW_male h₁ < devineIBW_male h₂ ∧
    devineIBW_female h₁ < devineIBW_female h₂ := by
  unfold devineIBW_male devineIBW_female
  constructor <;> nlinarith

/-- Theorem 14: Male IBW > Female IBW at same height -/
theorem male_ibw_gt_female (h : ℝ) :
    devineIBW_male h > devineIBW_female h := by
  unfold devineIBW_male devineIBW_female; nlinarith

/-- Theorem 15: IBW is independent of actual body weight
    Key clinical point: IBW only depends on height and sex -/
theorem ibw_independent_of_weight (h : ℝ) (_w₁ _w₂ : ℝ) :
    devineIBW_male h = devineIBW_male h ∧
    devineIBW_female h = devineIBW_female h := by
  exact ⟨rfl, rfl⟩
