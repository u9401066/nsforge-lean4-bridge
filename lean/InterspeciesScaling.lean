/-
  Experiment 094: Allometric Interspecies Scaling
  ================================================
  Animal-to-human PK prediction via allometric scaling,
  Dedrick time transformation, and MLP correction.

  Core relations:
  - CL = a · BW^0.75  (three-quarter power law)
  - Vd = a · BW^1.0   (linear with body weight)
  - t½ ∝ BW^0.25      (quarter-power scaling)
  - Dedrick time: τ = t / BW^0.25
  - MLP-corrected CL: CL_corr = CL · (MLP_human / MLP_animal)

  References:
  - Boxenbaum H. J Pharmacokinet Biopharm 1982;10:201-227.
  - Dedrick RL. J Pharmacokinet Biopharm 1973;1:435-461.
  - Mahmood I, Balian JD. Life Sci 1996;59:579-585.

  Mathematical foundations only — no clinical judgment.
-/
import Mathlib

noncomputable section

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Allometric power-law: Y = a · BW^b -/
def alloPow (a BW b : ℝ) : ℝ := a * BW ^ b

/-- Clearance scaling: CL = a · BW^0.75 -/
def clAllometric (a BW : ℝ) : ℝ := alloPow a BW (3/4)

/-- Volume of distribution scaling: Vd = a · BW^1.0 -/
def vdAllometric (a BW : ℝ) : ℝ := alloPow a BW 1

/-- Half-life scaling: t½ ∝ BW^0.25 -/
def halfLifeScale (a BW : ℝ) : ℝ := alloPow a BW (1/4)

/-- Dedrick pharmacokinetic time: τ = t / BW^0.25
    Transforms chronological time to a species-invariant time scale. -/
def dedrickTime (t BW : ℝ) : ℝ := t / BW ^ (1/4 : ℝ)

/-- Maximum life-span potential correction:
    CL_corr = CL_allo · (MLP_target / MLP_source) -/
def mlpCorrectedCL (cl_allo MLP_target MLP_source : ℝ) : ℝ :=
  cl_allo * (MLP_target / MLP_source)

/-- Predicted human PK parameter from animal data:
    P_human = P_animal · (BW_human / BW_animal)^b -/
def predictHuman (P_animal BW_human BW_animal b : ℝ) : ℝ :=
  P_animal * (BW_human / BW_animal) ^ b

-- ============================================================
-- Theorem 1: Allometric power is positive for positive inputs
-- ============================================================

theorem alloPow_pos (a BW b : ℝ) (ha : a > 0) (hBW : BW > 0) :
    alloPow a BW b > 0 := by
  unfold alloPow
  exact mul_pos ha (rpow_pos_of_pos hBW b)

-- ============================================================
-- Theorem 2: CL monotonically increases with body weight
-- ============================================================

theorem cl_mono (a BW₁ BW₂ : ℝ) (ha : a > 0) (h₁ : BW₁ > 0)
    (_h₂ : BW₂ > 0) (hlt : BW₁ < BW₂) :
    clAllometric a BW₁ < clAllometric a BW₂ := by
  unfold clAllometric alloPow
  apply mul_lt_mul_of_pos_left _ ha
  exact rpow_lt_rpow (le_of_lt h₁) hlt (by norm_num : (3:ℝ)/4 > 0)

-- ============================================================
-- Theorem 3: Vd is exactly linear in body weight
-- ============================================================

theorem vd_linear (a BW : ℝ) (_hBW : BW > 0) :
    vdAllometric a BW = a * BW := by
  unfold vdAllometric alloPow
  rw [rpow_one]

-- ============================================================
-- Theorem 4: Dedrick time is positive
-- ============================================================

theorem dedrickTime_pos (t BW : ℝ) (ht : t > 0) (hBW : BW > 0) :
    dedrickTime t BW > 0 := by
  unfold dedrickTime
  exact div_pos ht (rpow_pos_of_pos hBW (1/4 : ℝ))

-- ============================================================
-- Theorem 5: Larger animals have slower Dedrick time
--   (same chronological time → smaller τ for larger BW)
-- ============================================================

theorem dedrick_slower_for_larger (t BW₁ BW₂ : ℝ) (ht : t > 0)
    (h₁ : BW₁ > 0) (_h₂ : BW₂ > 0) (hlt : BW₁ < BW₂) :
    dedrickTime t BW₂ < dedrickTime t BW₁ := by
  unfold dedrickTime
  apply div_lt_div_of_pos_left ht
  · exact rpow_pos_of_pos h₁ _
  · exact rpow_lt_rpow (le_of_lt h₁) hlt (by norm_num : (1:ℝ)/4 > 0)

-- ============================================================
-- Theorem 6: MLP correction preserves positivity
-- ============================================================

theorem mlpCorrected_pos (cl MLP_t MLP_s : ℝ)
    (hcl : cl > 0) (hMLPt : MLP_t > 0) (hMLPs : MLP_s > 0) :
    mlpCorrectedCL cl MLP_t MLP_s > 0 := by
  unfold mlpCorrectedCL
  exact mul_pos hcl (div_pos hMLPt hMLPs)

-- ============================================================
-- Theorem 7: MLP correction is identity when species are same
-- ============================================================

theorem mlp_identity (cl MLP : ℝ) (hMLP : MLP > 0) :
    mlpCorrectedCL cl MLP MLP = cl := by
  unfold mlpCorrectedCL
  rw [div_self (ne_of_gt hMLP)]
  ring

-- ============================================================
-- Theorem 8: Prediction at reference weight is identity
-- ============================================================

theorem predict_at_ref (P BW b : ℝ) (hBW : BW > 0) :
    predictHuman P BW BW b = P := by
  unfold predictHuman
  rw [div_self (ne_of_gt hBW), one_rpow]
  ring

-- ============================================================
-- Theorem 9: Log-linearity of allometric prediction
--   log(P_human) = log(P_animal) + b · log(BW_h / BW_a)
-- ============================================================

theorem log_predictHuman (P BW_h BW_a b : ℝ) (hP : P > 0)
    (hBWh : BW_h > 0) (hBWa : BW_a > 0) :
    Real.log (predictHuman P BW_h BW_a b) =
    Real.log P + b * Real.log (BW_h / BW_a) := by
  unfold predictHuman
  have hratio_pos : BW_h / BW_a > 0 := div_pos hBWh hBWa
  have hrpow_pos : (BW_h / BW_a) ^ b > 0 := rpow_pos_of_pos hratio_pos b
  rw [Real.log_mul (ne_of_gt hP) (ne_of_gt hrpow_pos)]
  rw [Real.log_rpow hratio_pos]

-- ============================================================
-- Theorem 10: Composition — CL·t½ relates to Vd
--   CL_allo · halfLife_scale = a_cl · a_hl · BW^(3/4 + 1/4)
--                             = a_cl · a_hl · BW^1
-- ============================================================

theorem cl_halflife_product (a_cl a_hl BW : ℝ) (hBW : BW > 0) :
    clAllometric a_cl BW * halfLifeScale a_hl BW =
    (a_cl * a_hl) * BW ^ (1 : ℝ) := by
  unfold clAllometric halfLifeScale alloPow
  have h : BW ^ (3/4 : ℝ) * BW ^ (1/4 : ℝ) = BW ^ (1 : ℝ) := by
    rw [← Real.rpow_add hBW]
    norm_num
  calc a_cl * BW ^ (3/4 : ℝ) * (a_hl * BW ^ (1/4 : ℝ))
      = (a_cl * a_hl) * (BW ^ (3/4 : ℝ) * BW ^ (1/4 : ℝ)) := by ring
    _ = (a_cl * a_hl) * BW ^ (1 : ℝ) := by rw [h]

-- ============================================================
-- Theorem 11: Larger MLP_target increases corrected CL
-- ============================================================

theorem mlp_larger_target_increases (cl MLP_s MLP_t₁ MLP_t₂ : ℝ)
    (hcl : cl > 0) (hMLPs : MLP_s > 0)
    (_hMLPt₁ : MLP_t₁ > 0) (_hMLPt₂ : MLP_t₂ > 0)
    (hlt : MLP_t₁ < MLP_t₂) :
    mlpCorrectedCL cl MLP_t₁ MLP_s < mlpCorrectedCL cl MLP_t₂ MLP_s := by
  unfold mlpCorrectedCL
  apply mul_lt_mul_of_pos_left _ hcl
  exact div_lt_div_of_pos_right hlt hMLPs

-- ============================================================
-- Theorem 12: Scaling ratio — ratio of allometric predictions
--   predictHuman P BW_h BW_a b₁ / predictHuman P BW_h BW_a b₂
--   = (BW_h / BW_a)^(b₁ - b₂)
-- ============================================================

theorem predict_ratio (P BW_h BW_a b₁ b₂ : ℝ) (hP : P > 0)
    (hBWh : BW_h > 0) (hBWa : BW_a > 0) :
    predictHuman P BW_h BW_a b₁ / predictHuman P BW_h BW_a b₂ =
    (BW_h / BW_a) ^ (b₁ - b₂) := by
  unfold predictHuman
  have hratio : BW_h / BW_a > 0 := div_pos hBWh hBWa
  have hrpow₂ : (BW_h / BW_a) ^ b₂ > 0 := rpow_pos_of_pos hratio b₂
  rw [show P * (BW_h / BW_a) ^ b₁ / (P * (BW_h / BW_a) ^ b₂) =
    (BW_h / BW_a) ^ b₁ / (BW_h / BW_a) ^ b₂ from by
      field_simp]
  rw [← Real.rpow_sub hratio]

end
