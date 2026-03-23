/-
  Experiment 059: Volume of Distribution & Body Composition

  Formalizes Vd concepts:
  - Apparent volume of distribution = Amount / Concentration
  - Vd relates to tissue binding and lipophilicity
  - Body composition (lean mass, fat mass) affects Vd
  - Loading dose determination from Vd

  Pure mathematical relations — no clinical judgment.
-/
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Apparent volume of distribution: Vd = Amount / Cp. -/
noncomputable def apparentVd (amount cp : ℝ) : ℝ := amount / cp

/-- Total body water as fraction of body weight. -/
noncomputable def totalBodyWater (weight tbwFrac : ℝ) : ℝ := weight * tbwFrac

/-- Fat-adjusted Vd: Vd = Vd_lean × LBM + Vd_fat × FM. -/
noncomputable def compositeVd (vdLean lbm vdFat fm : ℝ) : ℝ :=
  vdLean * lbm + vdFat * fm

/-- Tissue-plasma partition coefficient: Kp = Ct / Cp. -/
noncomputable def partitionCoeff (ctissue cplasma : ℝ) : ℝ := ctissue / cplasma

/-- Vd from partition coefficients: Vd = Vp + Σ(Kp_i × Vt_i). -/
noncomputable def vdFromPartition (vp kp1 vt1 kp2 vt2 : ℝ) : ℝ :=
  vp + kp1 * vt1 + kp2 * vt2

-- ============================================================
-- Theorem 1: Vd recovers amount from concentration
-- ============================================================

theorem vd_times_cp (amount cp : ℝ) (hcp : cp > 0) :
    apparentVd amount cp * cp = amount := by
  unfold apparentVd; field_simp

-- ============================================================
-- Theorem 2: Higher Kp → larger Vd
-- ============================================================

theorem higher_kp_larger_vd (vp kp1_low kp1_high vt1 kp2 vt2 : ℝ)
    (hkp : kp1_low < kp1_high) (hvt1 : vt1 > 0) :
    vdFromPartition vp kp1_low vt1 kp2 vt2 < vdFromPartition vp kp1_high vt1 kp2 vt2 := by
  unfold vdFromPartition; nlinarith

-- ============================================================
-- Theorem 3: Zero tissue binding → Vd = Vp (stays in plasma)
-- ============================================================

theorem no_binding_vd_eq_vp (vp vt1 vt2 : ℝ) :
    vdFromPartition vp 0 vt1 0 vt2 = vp := by
  unfold vdFromPartition; ring

-- ============================================================
-- Theorem 4: Composite Vd is linear in body composition
-- ============================================================

theorem composite_vd_additive (vdLean lbm₁ lbm₂ vdFat fm₁ fm₂ : ℝ) :
    compositeVd vdLean (lbm₁ + lbm₂) vdFat (fm₁ + fm₂) =
    compositeVd vdLean lbm₁ vdFat fm₁ + compositeVd vdLean lbm₂ vdFat fm₂ := by
  unfold compositeVd; ring

-- ============================================================
-- Theorem 5: Vd positive for positive amount and concentration
-- ============================================================

theorem vd_pos (amount cp : ℝ) (ha : amount > 0) (hcp : cp > 0) :
    apparentVd amount cp > 0 := by
  unfold apparentVd; exact div_pos ha hcp

-- ============================================================
-- Theorem 6: Same amount, higher Cp → smaller apparent Vd
-- ============================================================

theorem higher_cp_smaller_vd (amount cp₁ cp₂ : ℝ)
    (ha : amount > 0) (hcp₁ : cp₁ > 0) (hcp₂ : cp₂ > cp₁) :
    apparentVd amount cp₂ < apparentVd amount cp₁ := by
  unfold apparentVd
  exact div_lt_div_of_pos_left ha (by linarith) hcp₂

-- ============================================================
-- Theorem 7: TBW scales with weight
-- ============================================================

theorem tbw_scales (w₁ w₂ frac : ℝ) (hfrac : frac > 0) (hw : w₁ < w₂) :
    totalBodyWater w₁ frac < totalBodyWater w₂ frac := by
  unfold totalBodyWater
  exact mul_lt_mul_of_pos_right hw hfrac

-- ============================================================
-- Theorem 8: Fat-free body has simpler Vd
-- ============================================================

theorem no_fat_simple_vd (vdLean lbm vdFat : ℝ) :
    compositeVd vdLean lbm vdFat 0 = vdLean * lbm := by
  unfold compositeVd; ring

-- ============================================================
-- Theorem 9: Doubling amount doubles apparent Vd (at same Cp)
-- ============================================================

theorem double_amount_double_vd (amount cp : ℝ) :
    apparentVd (2 * amount) cp = 2 * apparentVd amount cp := by
  unfold apparentVd; ring

-- ============================================================
-- Theorem 10: Partition coefficient is 1 when tissues = plasma
-- ============================================================

theorem kp_one_when_equal (c : ℝ) (hc : c > 0) :
    partitionCoeff c c = 1 := by
  unfold partitionCoeff; exact div_self (ne_of_gt hc)

-- ============================================================
-- Theorem 11: Composite Vd non-negative for non-negative inputs
-- ============================================================

theorem composite_vd_nonneg (vdLean lbm vdFat fm : ℝ)
    (hvl : vdLean ≥ 0) (hlbm : lbm ≥ 0) (hvf : vdFat ≥ 0) (hfm : fm ≥ 0) :
    compositeVd vdLean lbm vdFat fm ≥ 0 := by
  unfold compositeVd
  have h1 : vdLean * lbm ≥ 0 := mul_nonneg hvl hlbm
  have h2 : vdFat * fm ≥ 0 := mul_nonneg hvf hfm
  linarith

-- ============================================================
-- Theorem 12: More fat → larger composite Vd (for lipophilic drugs)
-- ============================================================

theorem more_fat_larger_vd (vdLean lbm vdFat fm₁ fm₂ : ℝ)
    (hvf : vdFat > 0) (hfm : fm₁ < fm₂) :
    compositeVd vdLean lbm vdFat fm₁ < compositeVd vdLean lbm vdFat fm₂ := by
  unfold compositeVd; nlinarith
