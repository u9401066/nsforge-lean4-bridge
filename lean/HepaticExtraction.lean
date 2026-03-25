import Mathlib.Tactic

/-!
# Experiment 031: Hepatic Extraction & First-Pass Effect

Formal verification of hepatic drug clearance models.

## Clinical Context
- Liver is the primary drug-metabolizing organ
- Hepatic extraction ratio (E) determines how much drug is removed per pass
- E = CL_hepatic / Q_hepatic (Q = hepatic blood flow)
- High extraction drugs (E > 0.7): lidocaine, propofol, fentanyl
  → CL ≈ hepatic blood flow (flow-limited)
- Low extraction drugs (E < 0.3): diazepam, warfarin
  → CL ≈ fu × CL_intrinsic (capacity-limited)
- Well-stirred model: CL_H = Q × fu × CL_int / (Q + fu × CL_int)

## Safety Relevance
- Liver failure → reduced CL_int → reduced extraction → drug accumulation
- Reduced hepatic flow (shock, β-blockers) → reduced CL for high-E drugs
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Hepatic clearance parameters -/
structure HepaticParams where
  Q : ℝ       -- Hepatic blood flow (L/min)
  fu : ℝ      -- Free fraction
  CL_int : ℝ  -- Intrinsic clearance (L/min)
  hQ : Q > 0
  hfu : fu > 0
  hfu_le : fu ≤ 1
  hCLint : CL_int > 0

/-- Well-stirred model: hepatic clearance -/
noncomputable def hepaticCL (p : HepaticParams) : ℝ :=
  p.Q * p.fu * p.CL_int / (p.Q + p.fu * p.CL_int)

/-- Extraction ratio -/
noncomputable def extractionRatio (p : HepaticParams) : ℝ :=
  hepaticCL p / p.Q

/-- Bioavailability (fraction escaping first pass) -/
noncomputable def bioavailability (E : ℝ) : ℝ := 1 - E

-- ============================================================
-- Theorem 1: Hepatic CL is positive
-- ============================================================

theorem hepaticCL_pos (p : HepaticParams) : hepaticCL p > 0 := by
  unfold hepaticCL
  apply div_pos
  · exact mul_pos (mul_pos p.hQ p.hfu) p.hCLint
  · exact add_pos p.hQ (mul_pos p.hfu p.hCLint)

-- ============================================================
-- Theorem 2: Hepatic CL < hepatic blood flow (CL can't exceed flow)
-- ============================================================

theorem hepaticCL_lt_flow (p : HepaticParams) : hepaticCL p < p.Q := by
  unfold hepaticCL
  have hfuCL : p.fu * p.CL_int > 0 := mul_pos p.hfu p.hCLint
  have hdenom : p.Q + p.fu * p.CL_int > 0 := add_pos p.hQ hfuCL
  rw [div_lt_iff₀ hdenom]
  have : p.Q ^ 2 > 0 := sq_pos_of_pos p.hQ
  nlinarith

-- ============================================================
-- Theorem 3: Extraction ratio < 1
-- ============================================================

theorem extraction_lt_one (p : HepaticParams) : extractionRatio p < 1 := by
  unfold extractionRatio
  rw [div_lt_one p.hQ]
  exact hepaticCL_lt_flow p

-- ============================================================
-- Theorem 4: Extraction ratio is positive
-- ============================================================

theorem extraction_pos (p : HepaticParams) : extractionRatio p > 0 := by
  unfold extractionRatio
  exact div_pos (hepaticCL_pos p) p.hQ

-- ============================================================
-- Theorem 5: Bioavailability is between 0 and 1 when E ∈ (0,1)
-- ============================================================

theorem bioavail_pos (E : ℝ) (hE : E < 1) : bioavailability E > 0 := by
  unfold bioavailability; linarith

theorem bioavail_le_one (E : ℝ) (hE : E ≥ 0) : bioavailability E ≤ 1 := by
  unfold bioavailability; linarith

-- ============================================================
-- Theorem 7: Higher extraction → lower bioavailability
-- ============================================================

theorem higher_extraction_lower_bioavail (E₁ E₂ : ℝ) (h : E₁ < E₂) :
    bioavailability E₂ < bioavailability E₁ := by
  unfold bioavailability; linarith

-- ============================================================
-- Theorem 8: CL approaches Q when CL_int >> Q (flow-limited)
-- High intrinsic clearance means CL ≈ Q
-- We prove: CL_H > Q * fu * CL_int / (Q + fu * CL_int) which is just def
-- Instead: CL_H / Q = E, and E increases with CL_int
-- ============================================================

theorem hepaticCL_increases_with_CLint (Q fu CL₁ CL₂ : ℝ)
    (hQ : Q > 0) (hfu : fu > 0) (hfu1 : fu ≤ 1)
    (hCL₁ : CL₁ > 0) (hCL₂ : CL₂ > 0) (h : CL₁ < CL₂) :
    let p₁ : HepaticParams := ⟨Q, fu, CL₁, hQ, hfu, hfu1, hCL₁⟩
    let p₂ : HepaticParams := ⟨Q, fu, CL₂, hQ, hfu, hfu1, hCL₂⟩
    hepaticCL p₁ < hepaticCL p₂ := by
  simp only [hepaticCL]
  have hfuCL₁ : fu * CL₁ > 0 := mul_pos hfu hCL₁
  have hfuCL₂ : fu * CL₂ > 0 := mul_pos hfu hCL₂
  have hd₁ : Q + fu * CL₁ > 0 := add_pos hQ hfuCL₁
  have hd₂ : Q + fu * CL₂ > 0 := add_pos hQ hfuCL₂
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hQ2fu : Q ^ 2 * fu > 0 := mul_pos (sq_pos_of_pos hQ) hfu
  nlinarith [mul_comm (fu * CL₁) (fu * CL₂)]

-- ============================================================
-- Theorem 9: Zero extraction → full bioavailability
-- ============================================================

theorem zero_extraction_full_bioavail : bioavailability 0 = 1 := by
  unfold bioavailability; ring

-- ============================================================
-- Theorem 10: Hepatic CL increases with flow (for given E)
-- ============================================================

theorem hepaticCL_increases_with_flow (Q₁ Q₂ fu CL_int : ℝ)
    (hQ₁ : Q₁ > 0) (hQ₂ : Q₂ > 0) (hfu : fu > 0) (hfu1 : fu ≤ 1)
    (hCLint : CL_int > 0) (h : Q₁ < Q₂) :
    let p₁ : HepaticParams := ⟨Q₁, fu, CL_int, hQ₁, hfu, hfu1, hCLint⟩
    let p₂ : HepaticParams := ⟨Q₂, fu, CL_int, hQ₂, hfu, hfu1, hCLint⟩
    hepaticCL p₁ < hepaticCL p₂ := by
  simp only [hepaticCL]
  have hfuCL : fu * CL_int > 0 := mul_pos hfu hCLint
  have hd₁ : Q₁ + fu * CL_int > 0 := add_pos hQ₁ hfuCL
  have hd₂ : Q₂ + fu * CL_int > 0 := add_pos hQ₂ hfuCL
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hfcl2 : (fu * CL_int) ^ 2 > 0 := sq_pos_of_pos hfuCL
  nlinarith

-- ============================================================
-- Theorem 11: Extraction ratio increases with fu (↑ free fraction → ↑ E)
-- ============================================================

theorem extraction_increases_with_fu (Q fu₁ fu₂ CL_int : ℝ)
    (hQ : Q > 0) (hfu₁ : fu₁ > 0) (hfu₂ : fu₂ > 0)
    (hfu₁_le : fu₁ ≤ 1) (hfu₂_le : fu₂ ≤ 1)
    (hCLint : CL_int > 0) (h : fu₁ < fu₂) :
    let p₁ : HepaticParams := ⟨Q, fu₁, CL_int, hQ, hfu₁, hfu₁_le, hCLint⟩
    let p₂ : HepaticParams := ⟨Q, fu₂, CL_int, hQ, hfu₂, hfu₂_le, hCLint⟩
    extractionRatio p₁ < extractionRatio p₂ := by
  simp only [extractionRatio, hepaticCL]
  have hfuCL₁ : fu₁ * CL_int > 0 := mul_pos hfu₁ hCLint
  have hfuCL₂ : fu₂ * CL_int > 0 := mul_pos hfu₂ hCLint
  have hd₁ : Q + fu₁ * CL_int > 0 := add_pos hQ hfuCL₁
  have hd₂ : Q + fu₂ * CL_int > 0 := add_pos hQ hfuCL₂
  rw [div_div, div_div, div_lt_div_iff₀ (mul_pos hd₁ hQ) (mul_pos hd₂ hQ)]
  -- Goal: Q * fu₁ * CL_int * ((Q + fu₂ * CL_int) * Q) < Q * fu₂ * CL_int * ((Q + fu₁ * CL_int) * Q)
  have expand₁ : Q * fu₁ * CL_int * ((Q + fu₂ * CL_int) * Q) =
    Q ^ 2 * CL_int * (fu₁ * Q + fu₁ * fu₂ * CL_int) := by ring
  have expand₂ : Q * fu₂ * CL_int * ((Q + fu₁ * CL_int) * Q) =
    Q ^ 2 * CL_int * (fu₂ * Q + fu₁ * fu₂ * CL_int) := by ring
  rw [expand₁, expand₂]
  apply mul_lt_mul_of_pos_left _ (mul_pos (sq_pos_of_pos hQ) hCLint)
  have : fu₁ * Q < fu₂ * Q := mul_lt_mul_of_pos_right h hQ
  linarith

-- ============================================================
-- Theorem 12: Extraction ratio decreases with Q (↑ blood flow → ↓ E)
-- ============================================================

theorem extraction_decreases_with_flow (Q₁ Q₂ fu CL_int : ℝ)
    (hQ₁ : Q₁ > 0) (hQ₂ : Q₂ > 0) (hfu : fu > 0) (hfu1 : fu ≤ 1)
    (hCLint : CL_int > 0) (h : Q₁ < Q₂) :
    let p₁ : HepaticParams := ⟨Q₁, fu, CL_int, hQ₁, hfu, hfu1, hCLint⟩
    let p₂ : HepaticParams := ⟨Q₂, fu, CL_int, hQ₂, hfu, hfu1, hCLint⟩
    extractionRatio p₂ < extractionRatio p₁ := by
  simp only [extractionRatio, hepaticCL]
  have hfuCL : fu * CL_int > 0 := mul_pos hfu hCLint
  have hd₁ : Q₁ + fu * CL_int > 0 := add_pos hQ₁ hfuCL
  have hd₂ : Q₂ + fu * CL_int > 0 := add_pos hQ₂ hfuCL
  rw [div_div, div_div, div_lt_div_iff₀ (mul_pos hd₂ hQ₂) (mul_pos hd₁ hQ₁)]
  have key : Q₂ * fu * CL_int * ((Q₁ + fu * CL_int) * Q₁) =
    fu * CL_int * (Q₁ ^ 2 * Q₂ + fu * CL_int * Q₁ * Q₂) := by ring
  have key2 : Q₁ * fu * CL_int * ((Q₂ + fu * CL_int) * Q₂) =
    fu * CL_int * (Q₁ * Q₂ ^ 2 + fu * CL_int * Q₁ * Q₂) := by ring
  rw [key2, key]
  have hfc : fu * CL_int > 0 := hfuCL
  apply mul_lt_mul_of_pos_left _ hfc
  have hQ₁Q₂ : Q₁ * Q₂ > 0 := mul_pos hQ₁ hQ₂
  nlinarith [mul_pos hQ₁ hQ₂]
