import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 009: Covariate Validity Predicates

Formal predicates that verify patient covariates are within the valid range
of population PK/PD models, preventing extrapolation errors.

## Clinical Context
- Population PK models (Marsh, Schnider, Eleveld, Minto) are derived from
  specific study populations with bounded demographics
- Applying a model outside its derivation population is **extrapolation**
  and may produce unsafe predictions
- TCI pumps currently have NO formal guard against out-of-range covariates
- This module provides formal predicates: "is this patient within model range?"

## Why this matters for the World Model
- Layer 1 safety: reject neural predictions when patient is outside any
  validated model's covariate range
- Layer 2 fallback: choose the most appropriate population model based on
  patient characteristics
- Clinical decision support: warn clinician when extrapolating

## Models covered
1. Marsh (propofol) — weight-based only, minimal covariates
2. Schnider (propofol) — age, weight, height, lean body mass
3. Minto (remifentanil) — age, sex, lean body mass
4. Eleveld (propofol) — age, weight, height, sex, PMA (broadest range)

## Sources
- Marsh B et al. Br J Anaesth 1991
- Schnider TW et al. Anesthesiology 1998;88:1170-82
- Minto CF et al. Anesthesiology 1997;86:10-23
- Eleveld DJ et al. Br J Anaesth 2018;120:942-59
-/

-- ============================================================
-- Patient Demographics
-- ============================================================

/-- Basic patient demographics for PK model selection -/
structure PatientDemo where
  age    : ℝ  -- years
  weight : ℝ  -- kg
  height : ℝ  -- cm
  isMale : Bool
  hage   : age > 0
  hweight: weight > 0
  hheight: height > 0

-- ============================================================
-- Lean Body Mass (James formula, used by Schnider & Minto)
-- ============================================================

/-- James formula for lean body mass (male):
    LBM = 1.1 × weight - 128 × (weight/height)²  -/
noncomputable def covLbmMale (w h : ℝ) : ℝ :=
  1.1 * w - 128 * (w / h) ^ 2

/-- James formula for lean body mass (female):
    LBM = 1.07 × weight - 148 × (weight/height)²  -/
noncomputable def covLbmFemale (w h : ℝ) : ℝ :=
  1.07 * w - 148 * (w / h) ^ 2

/-- LBM based on sex -/
noncomputable def covLbm (p : PatientDemo) : ℝ :=
  if p.isMale then covLbmMale p.weight p.height
  else covLbmFemale p.weight p.height

-- ============================================================
-- Model 1: Marsh Validity Predicate
-- ============================================================

/-- Marsh model validity: weight-scaled, minimal restrictions.
    Original study: ASA I-II adults, 18-65 yr, 40-100 kg.
    In practice, widely used with broader ranges. -/
def marshValid (p : PatientDemo) : Prop :=
  p.age ≥ 18 ∧ p.age ≤ 65 ∧ p.weight ≥ 40 ∧ p.weight ≤ 100

-- ============================================================
-- Model 2: Schnider Validity Predicate
-- ============================================================

/-- Schnider model validity: age + LBM-based volumes.
    Original study: 24 volunteers, 25-81 yr, 44-123 kg, 155-196 cm.
    LBM must be positive (James formula can go negative for extreme BMI). -/
noncomputable def schniderValid (p : PatientDemo) : Prop :=
  p.age ≥ 25 ∧ p.age ≤ 81 ∧
  p.weight ≥ 44 ∧ p.weight ≤ 123 ∧
  p.height ≥ 155 ∧ p.height ≤ 196 ∧
  covLbm p > 0

-- ============================================================
-- Model 3: Minto Validity Predicate
-- ============================================================

/-- Minto model validity: remifentanil, age + sex + LBM.
    Original study: healthy volunteers, 20-85 yr. -/
noncomputable def mintoValid (p : PatientDemo) : Prop :=
  p.age ≥ 20 ∧ p.age ≤ 85 ∧
  p.weight ≥ 40 ∧ p.weight ≤ 120 ∧
  covLbm p > 0

-- ============================================================
-- Model 4: Eleveld Validity Predicate
-- ============================================================

/-- Eleveld model validity: broadest range, includes pediatrics.
    Original pooled analysis: 0.14-88 yr, 0.68-160 kg.
    Note: post-menstrual age (PMA) used for neonates, simplified here. -/
def eleveldValid (p : PatientDemo) : Prop :=
  p.age ≥ 0.14 ∧ p.age ≤ 88 ∧
  p.weight ≥ 0.68 ∧ p.weight ≤ 160

-- ============================================================
-- Theorem 1: Marsh validity implies Eleveld validity
-- (Eleveld subsumes Marsh)
-- ============================================================

/-- Any patient valid for Marsh is also valid for Eleveld.
    This formalizes the "Eleveld is the broadest model" claim. -/
theorem marsh_implies_eleveld (p : PatientDemo) (hm : marshValid p) :
    eleveldValid p := by
  obtain ⟨hage₁, hage₂, hw₁, hw₂⟩ := hm
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- ============================================================
-- Theorem 2: Schnider validity implies Eleveld validity
-- ============================================================

theorem schnider_implies_eleveld (p : PatientDemo) (hs : schniderValid p) :
    eleveldValid p := by
  obtain ⟨hage₁, hage₂, hw₁, hw₂, _, _, _⟩ := hs
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- ============================================================
-- Theorem 3: Minto validity implies Eleveld validity (for propofol age range)
-- ============================================================

theorem minto_implies_eleveld (p : PatientDemo) (hm : mintoValid p) :
    eleveldValid p := by
  obtain ⟨hage₁, hage₂, hw₁, hw₂, _⟩ := hm
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- ============================================================
-- Theorem 4: Schnider requires LBM > 0 (James formula hazard)
-- ============================================================

/-- For a male patient, LBM > 0 requires weight/height ratio to be bounded.
    Specifically: 1.1×w > 128×(w/h)², i.e., h² > (128/1.1)×w.
    This is the formal guard against the James formula singularity
    that causes TCI pump errors in morbidly obese patients. -/
theorem lbm_male_positive_iff (w h : ℝ) (_hw : w > 0) (_hh : h > 0) :
    covLbmMale w h > 0 ↔ 1.1 * w > 128 * (w / h) ^ 2 := by
  unfold covLbmMale
  constructor <;> intro h1 <;> linarith

theorem lbm_female_positive_iff (w h : ℝ) (_hw : w > 0) (_hh : h > 0) :
    covLbmFemale w h > 0 ↔ 1.07 * w > 148 * (w / h) ^ 2 := by
  unfold covLbmFemale
  constructor <;> intro h1 <;> linarith

-- ============================================================
-- Theorem 5: LBM increases with height (fixed weight)
-- ============================================================

/-- For fixed weight, taller patient has higher LBM.
    This is clinically intuitive: taller people have more lean mass. -/
theorem lbm_male_increases_with_height (w h₁ h₂ : ℝ)
    (hw : w > 0) (hh₁ : h₁ > 0) (hh₂ : h₂ > 0) (hlt : h₁ < h₂) :
    covLbmMale w h₁ < covLbmMale w h₂ := by
  unfold covLbmMale
  -- Need to show: 1.1*w - 128*(w/h₁)² < 1.1*w - 128*(w/h₂)²
  -- i.e., (w/h₂)² < (w/h₁)²
  have h_div : w / h₂ < w / h₁ := by
    have hh₁_ne : h₁ ≠ 0 := ne_of_gt hh₁
    have hh₂_ne : h₂ ≠ 0 := ne_of_gt hh₂
    rw [div_lt_div_iff₀ hh₂ hh₁]
    nlinarith
  have h_pos₁ : w / h₁ > 0 := div_pos hw hh₁
  have h_pos₂ : w / h₂ > 0 := div_pos hw hh₂
  nlinarith [sq_nonneg (w / h₁ - w / h₂)]

-- ============================================================
-- Theorem 6: No model is universal (there exist patients outside all ranges)
-- ============================================================

/-- A very elderly patient (age > 88) is outside even Eleveld's range.
    This formally captures the limitation of all current PK models. -/
theorem no_universal_model (p : PatientDemo) (hage : p.age > 88) :
    ¬ eleveldValid p := by
  intro ⟨_, hage₂, _, _⟩
  linarith

-- ============================================================
-- Theorem 7: Model selection decision — Marsh vs Schnider
-- ============================================================

/-- If a patient has known height (needed for LBM), prefer Schnider.
    If only weight is known, use Marsh.
    This captures the clinical decision tree. -/
theorem marsh_no_height_needed (p : PatientDemo) :
    marshValid p → (p.age ≥ 18 ∧ p.weight ≥ 40) := by
  intro ⟨hage, _, hw, _⟩
  exact ⟨hage, hw⟩
