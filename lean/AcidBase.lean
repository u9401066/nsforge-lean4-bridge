import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Experiment 037: Acid-Base & pH Pharmacokinetics

Formal verification of pH effects on drug ionization and distribution.

## Clinical Context
- Henderson-Hasselbalch: pH = pKa + log₁₀(A⁻/HA) for weak acids
- Ionized fraction depends on pH relative to pKa
- Only un-ionized drug crosses membranes (ion trapping)

## ⚠️ Connection to Local Anesthetic Pharmacology (Exp 042)
Local anesthetics are **weak bases** (pKa 7.6-8.9). Key clinical chain:
  tissue pH < pKa → ionized fraction > 50% → reduced nerve membrane penetration
  → slower onset / reduced efficacy
This is why LA works poorly in **infected/acidotic tissue**:
  inflammation → tissue acidosis → pH drops → more ionized → less drug crosses
The Henderson-Hasselbalch formulas here directly feed into Exp 042's onset model.

## Stewart Strong Ion Difference (Advanced Reference)
Stewart's physicochemical approach to acid-base is more mechanistic than
Henderson-Hasselbalch (independent variables: SID, Atot, pCO₂).
Status: **ancillary/advanced reference** — not formalized beyond basic pH effects.
Reference: Stewart PA. Can J Physiol Pharmacol 1983;61:1444-61.

## Model
  ionRatio(pH, pKa) = 10^(pH - pKa)
  fu = 1 / (1 + ionRatio)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Ionization ratio for weak acid: 10^(pH - pKa) -/
noncomputable def ionRatioAcid (pH pKa : ℝ) : ℝ := (10 : ℝ) ^ (pH - pKa)

/-- Ionization ratio for weak base: 10^(pKa - pH) -/
noncomputable def ionRatioBase (pH pKa : ℝ) : ℝ := (10 : ℝ) ^ (pKa - pH)

/-- Fraction un-ionized for weak acid -/
noncomputable def fractionUnionizedAcid (pH pKa : ℝ) : ℝ :=
  1 / (1 + ionRatioAcid pH pKa)

/-- Fraction un-ionized for weak base -/
noncomputable def fractionUnionizedBase (pH pKa : ℝ) : ℝ :=
  1 / (1 + ionRatioBase pH pKa)

/-- Effective membrane permeability (proportional to un-ionized fraction) -/
noncomputable def membranePerm (P₀ fu : ℝ) : ℝ := P₀ * fu

-- ============================================================
-- Theorem 1: Ion ratio is always positive
-- ============================================================

theorem ion_ratio_acid_pos (pH pKa : ℝ) :
    ionRatioAcid pH pKa > 0 := by
  unfold ionRatioAcid
  exact Real.rpow_pos_of_pos (by norm_num : (10:ℝ) > 0) _

-- ============================================================
-- Theorem 2: Fraction un-ionized is positive
-- ============================================================

theorem fu_acid_pos (pH pKa : ℝ) :
    fractionUnionizedAcid pH pKa > 0 := by
  unfold fractionUnionizedAcid
  apply div_pos one_pos
  linarith [ion_ratio_acid_pos pH pKa]

-- ============================================================
-- Theorem 3: Fraction un-ionized ≤ 1
-- ============================================================

theorem fu_acid_le_one (pH pKa : ℝ) :
    fractionUnionizedAcid pH pKa ≤ 1 := by
  unfold fractionUnionizedAcid
  rw [div_le_one (by linarith [ion_ratio_acid_pos pH pKa])]
  linarith [ion_ratio_acid_pos pH pKa]

-- ============================================================
-- Theorem 4: At pH = pKa, exactly 50% un-ionized (weak acid)
-- ============================================================

theorem fu_acid_half_at_pKa (pKa : ℝ) :
    fractionUnionizedAcid pKa pKa = 1 / 2 := by
  unfold fractionUnionizedAcid ionRatioAcid
  simp [sub_self, Real.rpow_zero]
  norm_num

-- ============================================================
-- Theorem 5: At pH = pKa, exactly 50% un-ionized (weak base)
-- ============================================================

theorem fu_base_half_at_pKa (pKa : ℝ) :
    fractionUnionizedBase pKa pKa = 1 / 2 := by
  unfold fractionUnionizedBase ionRatioBase
  simp [sub_self, Real.rpow_zero]
  norm_num

-- ============================================================
-- Theorem 6: Acid and base ion ratios multiply to 1
-- ============================================================

theorem acid_base_complementary (pH pKa : ℝ) :
    ionRatioAcid pH pKa * ionRatioBase pH pKa = 1 := by
  unfold ionRatioAcid ionRatioBase
  rw [← Real.rpow_add (by norm_num : (10:ℝ) > 0)]
  simp [sub_add_cancel]

-- ============================================================
-- Theorem 7: Higher un-ionized → higher permeability
-- ============================================================

theorem more_unionized_more_perm (P₀ fu₁ fu₂ : ℝ)
    (hP : P₀ > 0) (h : fu₁ < fu₂) :
    membranePerm P₀ fu₁ < membranePerm P₀ fu₂ := by
  unfold membranePerm
  exact mul_lt_mul_of_pos_left h hP

-- ============================================================
-- Theorem 8: Fully ionized → zero permeability
-- ============================================================

theorem fully_ionized_no_perm (P₀ : ℝ) :
    membranePerm P₀ 0 = 0 := by
  unfold membranePerm; ring

-- ============================================================
-- Theorem 9: Ion ratio base is always positive
-- ============================================================

theorem ion_ratio_base_pos (pH pKa : ℝ) :
    ionRatioBase pH pKa > 0 := by
  unfold ionRatioBase
  exact Real.rpow_pos_of_pos (by norm_num : (10:ℝ) > 0) _

-- ============================================================
-- Theorem 10: Permeability scales linearly with P₀
-- ============================================================

theorem perm_linear_in_P0 (P₁ P₂ fu : ℝ)
    (hfu : fu > 0) (h : P₁ < P₂) :
    membranePerm P₁ fu < membranePerm P₂ fu := by
  unfold membranePerm
  exact mul_lt_mul_of_pos_right h hfu

-- ============================================================
-- Theorem 11: Acidotic tissue reduces un-ionized base fraction
-- (Bridge to Exp 042: LA efficacy in infected tissue)
-- Clinical: pH↓ → ionRatioBase↑ → fu_base↓ → slower onset
-- ============================================================

/-- Lower pH means more ionized for weak bases.
    ionRatioBase = 10^(pKa - pH), so lower pH → larger exponent → larger ratio.
    Since fu = 1/(1 + ratio), larger ratio → smaller fu.
    This is why LA has reduced efficacy in acidotic/infected tissue. -/
theorem acidosis_reduces_base_fu (pH₁ pH₂ pKa : ℝ) (h : pH₁ < pH₂) :
    fractionUnionizedBase pH₁ pKa < fractionUnionizedBase pH₂ pKa := by
  unfold fractionUnionizedBase ionRatioBase
  -- 10^(pKa - pH₁) > 10^(pKa - pH₂) because pKa - pH₁ > pKa - pH₂
  have h10 : (10:ℝ) > 1 := by norm_num
  have hexp : (10:ℝ) ^ (pKa - pH₂) < (10:ℝ) ^ (pKa - pH₁) := by
    apply Real.rpow_lt_rpow_of_exponent_lt h10
    linarith
  have hpos₁ : (10:ℝ) ^ (pKa - pH₁) > 0 := Real.rpow_pos_of_pos (by norm_num) _
  have hpos₂ : (10:ℝ) ^ (pKa - pH₂) > 0 := Real.rpow_pos_of_pos (by norm_num) _
  have hd₁ : 1 + (10:ℝ) ^ (pKa - pH₁) > 0 := by linarith
  have hd₂ : 1 + (10:ℝ) ^ (pKa - pH₂) > 0 := by linarith
  -- 1/(1+a) < 1/(1+b) iff a > b (both positive)
  exact div_lt_div_of_pos_left one_pos hd₂ (by linarith)
