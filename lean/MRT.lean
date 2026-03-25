/-
  Experiment 075: Mean Residence Time (Statistical Moments)

  Formalizes the statistical-moment approach to pharmacokinetics:
  - AUC  (area under the curve, zeroth moment)
  - AUMC (area under the first-moment curve)
  - MRT  = AUMC / AUC  (mean residence time)
  - MAT  = 1 / ka  (mean absorption time, first-order)
  - MIT  (mean input time)
  - Vss  = CL × MRT

  Key theorems:
  - MRT positivity, MRT_iv = 1/ke for one-compartment IV bolus
  - MRT_oral = MRT_iv + MAT (additivity)
  - Vss = CL × MRT, monotonicity of MRT w.r.t. ke
  - AUC positivity, linearity under superposition

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Area under the curve (zeroth moment): represents ∫₀^∞ C(t) dt. -/
noncomputable def AUC (dose f cl : ℝ) : ℝ :=
  dose * f / cl

/-- Area under the first-moment curve: represents ∫₀^∞ t·C(t) dt. -/
noncomputable def AUMC (auc mrt : ℝ) : ℝ :=
  auc * mrt

/-- Mean Residence Time from statistical moments: MRT = AUMC / AUC. -/
noncomputable def MRT (aumc auc : ℝ) : ℝ :=
  aumc / auc

/-- MRT for one-compartment IV bolus: MRT_iv = 1 / ke. -/
noncomputable def MRT_iv (ke : ℝ) : ℝ :=
  1 / ke

/-- Mean Absorption Time for first-order absorption: MAT = 1 / ka. -/
noncomputable def MAT (ka : ℝ) : ℝ :=
  1 / ka

/-- Mean Input Time: general input duration term. -/
noncomputable def MIT (infusionTime : ℝ) : ℝ :=
  infusionTime / 2

/-- Steady-state volume of distribution: Vss = CL × MRT. -/
noncomputable def Vss (cl mrt : ℝ) : ℝ :=
  cl * mrt

/-- MRT for oral administration: MRT_oral = MRT_iv + MAT. -/
noncomputable def MRT_oral (ke ka : ℝ) : ℝ :=
  MRT_iv ke + MAT ka

-- ============================================================
-- Theorem 1: MRT is positive when AUMC and AUC are positive
-- ============================================================

theorem mrt_pos (aumc auc : ℝ) (haumc : aumc > 0) (hauc : auc > 0) :
    MRT aumc auc > 0 := by
  unfold MRT
  exact div_pos haumc hauc

-- ============================================================
-- Theorem 2: MRT recovers AUMC / AUC identity
-- ============================================================

theorem mrt_def_eq (aumc auc : ℝ) (hauc : auc ≠ 0) :
    MRT aumc auc * auc = aumc := by
  unfold MRT
  exact div_mul_cancel₀ aumc hauc

-- ============================================================
-- Theorem 3: MRT_iv = 1/ke (one-compartment IV bolus)
-- ============================================================

theorem mrt_iv_eq_inv_ke (ke : ℝ) :
    MRT_iv ke = ke⁻¹ := by
  unfold MRT_iv
  rw [one_div]

-- ============================================================
-- Theorem 4: MRT_iv is positive for positive ke
-- ============================================================

theorem mrt_iv_pos (ke : ℝ) (hke : ke > 0) :
    MRT_iv ke > 0 := by
  unfold MRT_iv
  exact div_pos one_pos hke

-- ============================================================
-- Theorem 5: MRT_oral = MRT_iv + MAT (additivity for oral route)
-- ============================================================

theorem mrt_oral_eq (ke ka : ℝ) :
    MRT_oral ke ka = 1 / ke + 1 / ka := by
  unfold MRT_oral MRT_iv MAT
  rfl

-- ============================================================
-- Theorem 6: MAT = 1/ka is positive for positive ka
-- ============================================================

theorem mat_pos (ka : ℝ) (hka : ka > 0) :
    MAT ka > 0 := by
  unfold MAT
  exact div_pos one_pos hka

-- ============================================================
-- Theorem 7: Vss = CL × MRT (volume-clearance-MRT relationship)
-- ============================================================

theorem vss_eq_cl_mul_mrt (cl mrt : ℝ) :
    Vss cl mrt = cl * mrt := by
  unfold Vss
  rfl

-- ============================================================
-- Theorem 8: Vss is positive for positive CL and MRT
-- ============================================================

theorem vss_pos (cl mrt : ℝ) (hcl : cl > 0) (hmrt : mrt > 0) :
    Vss cl mrt > 0 := by
  unfold Vss
  exact mul_pos hcl hmrt

-- ============================================================
-- Theorem 9: MRT_iv monotonically decreasing in ke (higher ke → lower MRT)
-- ============================================================

theorem mrt_iv_antimono (ke₁ ke₂ : ℝ) (hke₁ : ke₁ > 0) (hlt : ke₁ < ke₂) :
    MRT_iv ke₂ < MRT_iv ke₁ := by
  unfold MRT_iv
  exact div_lt_div_of_pos_left one_pos (by linarith) hlt

-- ============================================================
-- Theorem 10: AUC is positive for positive dose, F, and CL
-- ============================================================

theorem auc_pos (dose f cl : ℝ) (hdose : dose > 0) (hf : f > 0) (hcl : cl > 0) :
    AUC dose f cl > 0 := by
  unfold AUC
  exact div_pos (mul_pos hdose hf) hcl

-- ============================================================
-- Theorem 11: Linear superposition — MRT of combined system
--   If two processes have the same MRT, the combined MRT equals that value.
--   MRT((aumc₁+aumc₂)/(auc₁+auc₂)) when mrt₁ = mrt₂ = m → MRT = m
-- ============================================================

theorem mrt_additivity (auc₁ auc₂ m : ℝ) (hauc₁ : auc₁ > 0) (hauc₂ : auc₂ > 0) :
    MRT (AUMC auc₁ m + AUMC auc₂ m) (auc₁ + auc₂) = m := by
  unfold MRT AUMC
  have hsum : auc₁ + auc₂ ≠ 0 := ne_of_gt (add_pos hauc₁ hauc₂)
  field_simp

-- ============================================================
-- Theorem 12: MRT_oral > MRT_iv (oral always has longer MRT due to absorption)
-- ============================================================

theorem mrt_oral_gt_iv (ke ka : ℝ) (_hke : ke > 0) (hka : ka > 0) :
    MRT_oral ke ka > MRT_iv ke := by
  unfold MRT_oral
  have hmat : MAT ka > 0 := mat_pos ka hka
  linarith
