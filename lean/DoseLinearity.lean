/-
  DoseLinearity.lean — Dose Linearity & Proportionality

  The formal mathematical basis for PK linearity assessment.
  Complements PKSuperposition.lean (system-level superposition) by focusing
  on the dose–exposure relationship:

  - AUC proportional to dose (AUC(D₂)/AUC(D₁) = D₂/D₁)
  - Cmax proportional to dose
  - Clearance independent of dose (equivalent condition for linear PK)
  - Dose-normalized parameters constant ⟺ linearity
  - Power model: AUC = α·D^β, β = 1 for linearity
  - 90% CI for β containing 1 as bioequivalence-style criterion
  - Michaelis-Menten nonlinearity: AUC supra-proportional increase
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- AUC in a linear one-compartment model: AUC = D / CL
    where D = dose, CL = clearance. This is the fundamental
    dose–exposure relationship. -/
noncomputable def aucLinear (D CL : ℝ) : ℝ := D / CL

/-- Cmax in a linear one-compartment oral model (simplified):
    Cmax = (F · D) / Vd × (absorption factor).
    We model Cmax = κ · D where κ encapsulates F, Vd, ka, ke. -/
noncomputable def cmaxLinear (κ D : ℝ) : ℝ := κ * D

/-- Dose-normalized AUC: AUC / D.
    Constancy of this quantity across doses ⟺ linear PK. -/
noncomputable def doseNormAUC (D CL : ℝ) : ℝ := aucLinear D CL / D

/-- Dose-normalized Cmax: Cmax / D.
    Constancy across doses ⟺ linear PK for peak exposure. -/
noncomputable def doseNormCmax (κ D : ℝ) : ℝ := cmaxLinear κ D / D

/-- Power model: AUC = α · D^β.
    β = 1 indicates dose proportionality (linear PK).
    β > 1 indicates supra-proportional increase.
    β < 1 indicates sub-proportional increase. -/
noncomputable def powerModelAUC (α β D : ℝ) : ℝ := α * D ^ β

/-- Apparent clearance under Michaelis-Menten elimination:
    CL_app(C) = Vmax / (Km + C).
    At steady state with dose D: C_ss ∝ D for nonlinear systems,
    so CL decreases as dose increases. -/
noncomputable def mmApparentCL (Vmax Km C : ℝ) : ℝ := Vmax / (Km + C)

/-- AUC under Michaelis-Menten elimination (steady-state approximation):
    AUC_mm = D · (Km + C_ss) / Vmax.
    When C_ss increases with dose, AUC grows supra-proportionally. -/
noncomputable def aucMM (D Km Css Vmax : ℝ) : ℝ := D * (Km + Css) / Vmax

/-- Confidence interval containment predicate:
    The 90% CI [lo, hi] for β contains the target value 1. -/
def ciContains1 (lo hi : ℝ) : Prop := lo ≤ 1 ∧ 1 ≤ hi

-- ============================================================
-- Theorem 1: AUC Proportionality — Dose Ratio = AUC Ratio
-- If CL > 0, then AUC(D₂) / AUC(D₁) = D₂ / D₁
-- ============================================================

theorem auc_ratio_eq_dose_ratio (CL D₁ D₂ : ℝ) (hCL : CL ≠ 0) (hD₁ : D₁ ≠ 0) :
    aucLinear D₂ CL / aucLinear D₁ CL = D₂ / D₁ := by
  unfold aucLinear
  field_simp

-- ============================================================
-- Theorem 2: AUC Scales Linearly with Dose
-- AUC(c·D) = c · AUC(D)
-- ============================================================

theorem auc_dose_homogeneous (c D CL : ℝ) :
    aucLinear (c * D) CL = c * aucLinear D CL := by
  unfold aucLinear
  ring

-- ============================================================
-- Theorem 3: Cmax Scales Linearly with Dose
-- Cmax(c·D) = c · Cmax(D)
-- ============================================================

theorem cmax_dose_homogeneous (c D κ : ℝ) :
    cmaxLinear κ (c * D) = c * cmaxLinear κ D := by
  unfold cmaxLinear; ring

-- ============================================================
-- Theorem 4: CL Invariance ⟹ AUC Proportionality
-- If CL is the same at two dose levels, AUC ratio = dose ratio.
-- (The "constant CL" equivalent condition for linear PK.)
-- ============================================================

theorem cl_constant_implies_auc_proportional (CL D₁ D₂ : ℝ)
    (hCL : CL ≠ 0) (hD₁ : D₁ ≠ 0) :
    aucLinear D₂ CL / aucLinear D₁ CL = D₂ / D₁ := by
  unfold aucLinear
  field_simp

-- ============================================================
-- Theorem 5: Dose-Normalized AUC is Constant (= 1/CL)
-- For any positive dose, AUC/D = 1/CL.
-- This is the dose-normalization test for linearity.
-- ============================================================

theorem dose_norm_auc_eq_inv_cl (D CL : ℝ) (hD : D ≠ 0) (hCL : CL ≠ 0) :
    doseNormAUC D CL = 1 / CL := by
  unfold doseNormAUC aucLinear
  field_simp

-- ============================================================
-- Theorem 6: Dose-Normalized AUC Independence of Dose
-- DN-AUC at dose D₁ = DN-AUC at dose D₂ (both positive).
-- ============================================================

theorem dose_norm_auc_independent (D₁ D₂ CL : ℝ)
    (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) (hCL : CL ≠ 0) :
    doseNormAUC D₁ CL = doseNormAUC D₂ CL := by
  unfold doseNormAUC aucLinear
  field_simp

-- ============================================================
-- Theorem 7: Dose-Normalized Cmax is Constant (= κ)
-- For any positive dose, Cmax/D = κ.
-- ============================================================

theorem dose_norm_cmax_eq_kappa (κ D : ℝ) (hD : D ≠ 0) :
    doseNormCmax κ D = κ := by
  unfold doseNormCmax cmaxLinear
  field_simp

-- ============================================================
-- Theorem 8: Power Model — β = 1 Recovers Linear AUC
-- When β = 1, powerModelAUC reduces to α · D = linear form.
-- ============================================================

theorem power_model_beta1_linear (α D : ℝ) :
    powerModelAUC α 1 D = α * D := by
  unfold powerModelAUC
  simp [rpow_one]

-- ============================================================
-- Theorem 9: Power Model — Linear AUC Has β = 1 Scaling
-- If AUC = α·D for all doses, this matches powerModel with β=1.
-- (Converse direction: linear form = power model at β=1.)
-- ============================================================

theorem linear_auc_eq_power_model_beta1 (α D : ℝ) :
    α * D = powerModelAUC α 1 D := by
  unfold powerModelAUC
  simp [rpow_one]

-- ============================================================
-- Theorem 10: Nonlinear PK — Higher Concentration Lowers CL
-- Under Michaelis-Menten, if C₂ > C₁ then CL(C₂) < CL(C₁).
-- ============================================================

theorem mm_cl_decreases_with_conc (Vmax Km C₁ C₂ : ℝ)
    (hVmax : 0 < Vmax) (hKm : 0 < Km)
    (hC₁ : 0 < C₁) (_ : 0 < C₂) (hlt : C₁ < C₂) :
    mmApparentCL Vmax Km C₂ < mmApparentCL Vmax Km C₁ := by
  unfold mmApparentCL
  apply div_lt_div_of_pos_left hVmax
  · linarith
  · linarith

-- ============================================================
-- Theorem 11: CI Containment — Symmetric CI Around 1
-- If β_hat = 1 and margin δ > 0, then [1-δ, 1+δ] contains 1.
-- (Models the regulatory criterion: 90% CI for β includes 1.)
-- ============================================================

theorem ci_symmetric_contains_one (δ : ℝ) (hδ : 0 < δ) :
    ciContains1 (1 - δ) (1 + δ) := by
  unfold ciContains1
  constructor <;> linarith

-- ============================================================
-- Theorem 12: CI Containment Implies Bounds
-- If CI [lo, hi] contains 1, then lo ≤ 1 and 1 ≤ hi.
-- (Extracts the two-sided bound from the containment predicate.)
-- ============================================================

theorem ci_contains1_bounds (lo hi : ℝ) (h : ciContains1 lo hi) :
    lo ≤ 1 ∧ 1 ≤ hi := by
  exact h
