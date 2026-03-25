/-
  Experiment 089: Moment Analysis — Advanced Statistical Moments in PK

  Extends beyond basic MRT (exp075) to cover deeper statistical moment theory:
  - Higher-order moments: variance of residence time (VRT)
  - CL = Dose / AUC derivation and scaling properties
  - Dose proportionality: AUC scales linearly with dose
  - Bioavailability-adjusted moments
  - Moment ratio relationships
  - Vss decomposition and bounds
  - Moment scaling under linear pharmacokinetics

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Area under the curve (zeroth moment) for linear PK: AUC = Dose · F / CL. -/
noncomputable def AUC_moment (dose F CL : ℝ) : ℝ := dose * F / CL

/-- Clearance derived from dose and AUC: CL = Dose · F / AUC. -/
noncomputable def CL_from_AUC (dose F auc : ℝ) : ℝ := dose * F / auc

/-- Mean residence time: MRT = AUMC / AUC. -/
noncomputable def MRT_moment (aumc auc : ℝ) : ℝ := aumc / auc

/-- Second moment normalized: S₂ = ∫t²·C dt / AUC (second moment about origin). -/
noncomputable def SecondMoment (auc_t2 auc : ℝ) : ℝ := auc_t2 / auc

/-- Variance of residence time: VRT = S₂ - MRT². -/
noncomputable def VRT (secondMom mrt : ℝ) : ℝ := secondMom - mrt ^ 2

/-- Steady-state volume: Vss = CL × MRT. -/
noncomputable def Vss_moment (cl mrt : ℝ) : ℝ := cl * mrt

/-- Relative bioavailability from AUC ratio: Frel = AUC_test / AUC_ref. -/
noncomputable def Frel (auc_test auc_ref : ℝ) : ℝ := auc_test / auc_ref

/-- Mean absorption time as difference: MAT = MRT_oral - MRT_iv. -/
noncomputable def MAT_diff (mrt_oral mrt_iv : ℝ) : ℝ := mrt_oral - mrt_iv

-- ============================================================
-- Theorem 1: CL recovery — CL_from_AUC equals the original CL
--   If AUC = Dose·F/CL, then Dose·F/AUC = CL
-- ============================================================

theorem cl_recovery (dose F CL : ℝ) (hCL : CL ≠ 0) (hF : F ≠ 0) (hdose : dose ≠ 0) :
    CL_from_AUC dose F (AUC_moment dose F CL) = CL := by
  unfold CL_from_AUC AUC_moment
  have h : dose * F ≠ 0 := mul_ne_zero hdose hF
  field_simp

-- ============================================================
-- Theorem 2: Dose proportionality — doubling dose doubles AUC
-- ============================================================

theorem auc_dose_proportional (dose F CL k : ℝ) :
    AUC_moment (k * dose) F CL = k * AUC_moment dose F CL := by
  unfold AUC_moment
  ring

-- ============================================================
-- Theorem 3: AUC ratio equals dose ratio (dose proportionality)
-- ============================================================

theorem auc_ratio_eq_dose_ratio (d₁ d₂ F CL : ℝ)
    (hCL : CL > 0) (hF : F > 0) (hd₁ : d₁ > 0) :
    AUC_moment d₂ F CL / AUC_moment d₁ F CL = d₂ / d₁ := by
  unfold AUC_moment
  have hcl_ne : CL ≠ 0 := ne_of_gt hCL
  have hf_ne : F ≠ 0 := ne_of_gt hF
  have hd₁_ne : d₁ ≠ 0 := ne_of_gt hd₁
  field_simp

-- ============================================================
-- Theorem 4: MRT positivity from positive moments
-- ============================================================

theorem mrt_moment_pos (aumc auc : ℝ) (haumc : aumc > 0) (hauc : auc > 0) :
    MRT_moment aumc auc > 0 := by
  unfold MRT_moment
  exact div_pos haumc hauc

-- ============================================================
-- Theorem 5: VRT is nonneg when second moment ≥ MRT²
-- ============================================================

theorem vrt_nonneg (s2 mrt : ℝ) (h : s2 ≥ mrt ^ 2) :
    VRT s2 mrt ≥ 0 := by
  unfold VRT
  linarith

-- ============================================================
-- Theorem 6: MAT ≥ 0 when MRT_oral ≥ MRT_iv
-- ============================================================

theorem mat_diff_nonneg (mrt_oral mrt_iv : ℝ) (h : mrt_oral ≥ mrt_iv) :
    MAT_diff mrt_oral mrt_iv ≥ 0 := by
  unfold MAT_diff
  linarith

-- ============================================================
-- Theorem 7: Vss positivity
-- ============================================================

theorem vss_moment_pos (cl mrt : ℝ) (hcl : cl > 0) (hmrt : mrt > 0) :
    Vss_moment cl mrt > 0 := by
  unfold Vss_moment
  exact mul_pos hcl hmrt

-- ============================================================
-- Theorem 8: Vss from moments — Vss = Dose·F · AUMC / AUC²
--   Since CL = Dose·F/AUC and MRT = AUMC/AUC,
--   Vss = CL × MRT = (Dose·F/AUC) × (AUMC/AUC) = Dose·F·AUMC/AUC²
-- ============================================================

theorem vss_from_moments (dose F auc aumc : ℝ) (hauc : auc ≠ 0) :
    Vss_moment (CL_from_AUC dose F auc) (MRT_moment aumc auc) =
    dose * F * aumc / auc ^ 2 := by
  unfold Vss_moment CL_from_AUC MRT_moment
  field_simp

-- ============================================================
-- Theorem 9: Relative bioavailability — Frel = 1 when AUCs equal
-- ============================================================

theorem frel_eq_one (auc : ℝ) (hauc : auc ≠ 0) :
    Frel auc auc = 1 := by
  unfold Frel
  exact div_self hauc

-- ============================================================
-- Theorem 10: AUC bioavailability scaling — changing F scales AUC
-- ============================================================

theorem auc_f_scaling (dose F₁ F₂ CL : ℝ) (hCL : CL ≠ 0) (hF₁ : F₁ ≠ 0)
    (hdose : dose ≠ 0) :
    AUC_moment dose F₂ CL / AUC_moment dose F₁ CL = F₂ / F₁ := by
  unfold AUC_moment
  field_simp

-- ============================================================
-- Theorem 11: Moment additivity — combined AUC of two doses
--   AUC(d₁+d₂) = AUC(d₁) + AUC(d₂) under linear PK
-- ============================================================

theorem auc_additivity (d₁ d₂ F CL : ℝ) :
    AUC_moment (d₁ + d₂) F CL = AUC_moment d₁ F CL + AUC_moment d₂ F CL := by
  unfold AUC_moment
  ring

-- ============================================================
-- Theorem 12: Vss scales with MRT — if MRT doubles, Vss doubles
-- ============================================================

theorem vss_mrt_scaling (cl mrt k : ℝ) :
    Vss_moment cl (k * mrt) = k * Vss_moment cl mrt := by
  unfold Vss_moment
  ring
