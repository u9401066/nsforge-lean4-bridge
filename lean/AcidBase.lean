import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Experiment 037: Acid-Base & pH Pharmacokinetics

Ideal monoprotic acid and base fractions at specified pH and pKa.

The symbol fu in this file denotes the fraction of the species in its
uncharged form. Protein binding requires a separate fraction and its own
assumptions. The linear permeability law considers only the uncharged
component. These algebraic properties establish neither a physiological
contact volume nor a tissue response.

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
  norm_num [Real.rpow_zero]

-- ============================================================
-- Theorem 5: At pH = pKa, exactly 50% un-ionized (weak base)
-- ============================================================

theorem fu_base_half_at_pKa (pKa : ℝ) :
    fractionUnionizedBase pKa pKa = 1 / 2 := by
  -- At equality both exponents reduce to the same pKa - pKa.
  exact fu_acid_half_at_pKa pKa

-- ============================================================
-- Theorem 6: Acid and base ion ratios multiply to 1
-- ============================================================

theorem acid_base_complementary (pH pKa : ℝ) :
    ionRatioAcid pH pKa * ionRatioBase pH pKa = 1 := by
  unfold ionRatioAcid ionRatioBase
  rw [← Real.rpow_add (by norm_num : (10:ℝ) > 0)]
  rw [show pH - pKa + (pKa - pH) = 0 by ring, Real.rpow_zero]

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
-- ============================================================

/-- Lower pH means more ionized for weak bases.
    ionRatioBase = 10^(pKa - pH), so lower pH → larger exponent → larger ratio.
    Since fu = 1/(1 + ratio), a larger ratio gives a smaller fu. -/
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
