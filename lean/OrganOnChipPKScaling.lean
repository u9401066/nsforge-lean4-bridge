/-
  Experiment 111: Organ-on-Chip PK Scaling
  =========================================
  In vitro–in vivo extrapolation (IVIVE) from microfluidic
  organ-on-chip systems to human PK parameters.

  Core concepts:
  - IVIVE scaling factor: SF = HPGL × liverWeight
  - Scaled CLint: CLint_vivo = CLint_vitro × SF
  - Well-stirred model: CL_H = Q × fu × CLint / (Q + fu × CLint)
  - Microfluidic CL scaling: chip clearance via flow-mediated extraction
  - Allometric bridge: chip → animal → human via power-law
  - Protein binding correction: fu adjustment in IVIVE pipeline

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- IVIVE scaling factor: hepatocellularity × liver weight.
    Converts per-million-cell CLint to whole-liver CLint. -/
def scalingFactor (HPGL liverWeight : ℝ) : ℝ := HPGL * liverWeight

/-- Scaled intrinsic clearance: in vitro CLint × scaling factor. -/
def scaledCLint (CLint_vitro HPGL liverWeight : ℝ) : ℝ :=
  CLint_vitro * HPGL * liverWeight

/-- Well-stirred model hepatic clearance.
    CL_H = Q · fu · CLint / (Q + fu · CLint) -/
def wellStirredCL (Q fu CLint : ℝ) : ℝ :=
  Q * fu * CLint / (Q + fu * CLint)

/-- Microfluidic chip extraction ratio: E_chip = CL_chip / Q_chip -/
def chipExtraction (CL_chip Q_chip : ℝ) : ℝ := CL_chip / Q_chip

/-- Allometric bridge: scale chip-derived parameter to human.
    Y_human = Y_chip × (W_human / W_ref)^b -/
def allometricBridge (Y_chip W_human W_ref b : ℝ) : ℝ :=
  Y_chip * (W_human / W_ref) ^ b

/-- Protein-binding corrected CLint: CLint_corrected = CLint × (fu_plasma / fu_incubation) -/
def fuCorrectedCLint (CLint fu_plasma fu_incubation : ℝ) : ℝ :=
  CLint * (fu_plasma / fu_incubation)

/-- Total hepatocyte number in whole liver -/
def totalHepatocytes (HPGL liverWeight : ℝ) : ℝ := HPGL * liverWeight

-- ============================================================
-- Theorem 1: Scaling factor is positive
-- ============================================================

theorem scalingFactor_pos (HPGL liverWeight : ℝ)
    (hH : HPGL > 0) (hL : liverWeight > 0) :
    scalingFactor HPGL liverWeight > 0 := by
  unfold scalingFactor
  exact mul_pos hH hL

-- ============================================================
-- Theorem 2: Scaled CLint is positive
-- ============================================================

theorem scaledCLint_pos (CLint_vitro HPGL liverWeight : ℝ)
    (hCL : CLint_vitro > 0) (hH : HPGL > 0) (hL : liverWeight > 0) :
    scaledCLint CLint_vitro HPGL liverWeight > 0 := by
  unfold scaledCLint
  exact mul_pos (mul_pos hCL hH) hL

-- ============================================================
-- Theorem 3: Scaled CLint monotone in hepatocellularity
-- Higher HPGL → higher whole-liver CLint
-- ============================================================

theorem scaledCLint_mono_HPGL (CLint_vitro HPGL₁ HPGL₂ liverWeight : ℝ)
    (hCL : CLint_vitro > 0) (_hH₁ : HPGL₁ > 0) (_hH₂ : HPGL₂ > 0)
    (hL : liverWeight > 0) (hlt : HPGL₁ < HPGL₂) :
    scaledCLint CLint_vitro HPGL₁ liverWeight <
    scaledCLint CLint_vitro HPGL₂ liverWeight := by
  unfold scaledCLint
  have h1 : CLint_vitro * HPGL₁ < CLint_vitro * HPGL₂ :=
    mul_lt_mul_of_pos_left hlt hCL
  exact mul_lt_mul_of_pos_right h1 hL

-- ============================================================
-- Theorem 4: Well-stirred CL is positive
-- ============================================================

theorem wellStirredCL_pos (Q fu CLint : ℝ)
    (hQ : Q > 0) (hfu : fu > 0) (hCL : CLint > 0) :
    wellStirredCL Q fu CLint > 0 := by
  unfold wellStirredCL
  apply div_pos
  · exact mul_pos (mul_pos hQ hfu) hCL
  · exact add_pos hQ (mul_pos hfu hCL)

-- ============================================================
-- Theorem 5: Well-stirred CL < hepatic blood flow
-- (Clearance cannot exceed organ blood flow)
-- ============================================================

theorem wellStirredCL_lt_flow (Q fu CLint : ℝ)
    (hQ : Q > 0) (hfu : fu > 0) (hCL : CLint > 0) :
    wellStirredCL Q fu CLint < Q := by
  unfold wellStirredCL
  have hfuCL : fu * CLint > 0 := mul_pos hfu hCL
  have hdenom : Q + fu * CLint > 0 := add_pos hQ hfuCL
  rw [div_lt_iff₀ hdenom]
  have : Q ^ 2 > 0 := sq_pos_of_pos hQ
  nlinarith

-- ============================================================
-- Theorem 6: Well-stirred CL monotone in CLint
-- Higher intrinsic clearance → higher hepatic clearance
-- ============================================================

theorem wellStirredCL_mono_CLint (Q fu CL₁ CL₂ : ℝ)
    (hQ : Q > 0) (hfu : fu > 0) (hCL₁ : CL₁ > 0) (hCL₂ : CL₂ > 0)
    (hlt : CL₁ < CL₂) :
    wellStirredCL Q fu CL₁ < wellStirredCL Q fu CL₂ := by
  unfold wellStirredCL
  have hfuCL₁ : fu * CL₁ > 0 := mul_pos hfu hCL₁
  have hfuCL₂ : fu * CL₂ > 0 := mul_pos hfu hCL₂
  have hd₁ : Q + fu * CL₁ > 0 := add_pos hQ hfuCL₁
  have hd₂ : Q + fu * CL₂ > 0 := add_pos hQ hfuCL₂
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hQ2fu : Q ^ 2 * fu > 0 := mul_pos (sq_pos_of_pos hQ) hfu
  nlinarith [mul_comm (fu * CL₁) (fu * CL₂)]

-- ============================================================
-- Theorem 7: Protein-binding corrected CLint is positive
-- ============================================================

theorem fuCorrectedCLint_pos (CLint fu_p fu_inc : ℝ)
    (hCL : CLint > 0) (hfp : fu_p > 0) (hfi : fu_inc > 0) :
    fuCorrectedCLint CLint fu_p fu_inc > 0 := by
  unfold fuCorrectedCLint
  exact mul_pos hCL (div_pos hfp hfi)

-- ============================================================
-- Theorem 8: Higher fu_plasma → higher corrected CLint
-- (More free drug → more available for metabolism)
-- ============================================================

theorem fuCorrectedCLint_mono_fu (CLint fu₁ fu₂ fu_inc : ℝ)
    (hCL : CLint > 0) (_hf₁ : fu₁ > 0) (_hf₂ : fu₂ > 0)
    (hfi : fu_inc > 0) (hlt : fu₁ < fu₂) :
    fuCorrectedCLint CLint fu₁ fu_inc <
    fuCorrectedCLint CLint fu₂ fu_inc := by
  unfold fuCorrectedCLint
  apply mul_lt_mul_of_pos_left _ hCL
  exact div_lt_div_of_pos_right hlt hfi

-- ============================================================
-- Theorem 9: Chip extraction ratio is between 0 and 1
-- (given CL_chip < Q_chip, both positive)
-- ============================================================

theorem chipExtraction_lt_one (CL_chip Q_chip : ℝ)
    (hQ : Q_chip > 0) (hlt : CL_chip < Q_chip) :
    chipExtraction CL_chip Q_chip < 1 := by
  unfold chipExtraction
  exact (div_lt_one hQ).mpr hlt

theorem chipExtraction_pos (CL_chip Q_chip : ℝ)
    (hCL : CL_chip > 0) (hQ : Q_chip > 0) :
    chipExtraction CL_chip Q_chip > 0 := by
  unfold chipExtraction
  exact div_pos hCL hQ

-- ============================================================
-- Theorem 10: Allometric bridge preserves positivity
-- ============================================================

theorem allometricBridge_pos (Y_chip W_human W_ref b : ℝ)
    (hY : Y_chip > 0) (hWh : W_human > 0) (hWr : W_ref > 0) :
    allometricBridge Y_chip W_human W_ref b > 0 := by
  unfold allometricBridge
  exact mul_pos hY (rpow_pos_of_pos (div_pos hWh hWr) b)

-- ============================================================
-- Theorem 11: Allometric bridge monotone in body weight
-- Larger target species → larger predicted parameter (for b > 0)
-- ============================================================

theorem allometricBridge_mono_weight (Y_chip W₁ W₂ W_ref b : ℝ)
    (hY : Y_chip > 0) (hW₁ : W₁ > 0) (_hW₂ : W₂ > 0)
    (hWr : W_ref > 0) (hb : b > 0) (hlt : W₁ < W₂) :
    allometricBridge Y_chip W₁ W_ref b <
    allometricBridge Y_chip W₂ W_ref b := by
  unfold allometricBridge
  apply mul_lt_mul_of_pos_left _ hY
  apply rpow_lt_rpow (le_of_lt (div_pos hW₁ hWr))
  · exact div_lt_div_of_pos_right hlt hWr
  · exact hb

-- ============================================================
-- Theorem 12: Total hepatocyte count scales with liver weight
-- (Doubling liver weight doubles total hepatocytes)
-- ============================================================

theorem totalHepatocytes_double (HPGL L : ℝ) (_hH : HPGL > 0) (_hL : L > 0) :
    totalHepatocytes HPGL (2 * L) = 2 * totalHepatocytes HPGL L := by
  unfold totalHepatocytes
  ring

end
