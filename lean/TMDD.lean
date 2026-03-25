/-
  TMDD.lean — Target-Mediated Drug Disposition

  When a drug binds with high affinity to a pharmacological target (receptor),
  the target itself becomes a significant elimination pathway. This creates
  concentration-dependent (nonlinear) PK:

  - At LOW concentrations: target-mediated clearance dominates → rapid elimination
  - At HIGH concentrations: targets saturate → linear clearance dominates

  Key concepts:
  - Quasi-steady-state (QSS) approximation: Kss = (koff + kint) / kon
  - Free vs bound drug fractions under QSS
  - Receptor saturation threshold
  - Michaelis-Menten-like nonlinear clearance from target binding

  Examples: monoclonal antibodies (bevacizumab, denosumab), some small molecules
  with high-affinity target binding.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- ============================================================
-- Definitions
-- ============================================================

/-- QSS constant: Kss = (koff + kint) / kon.
    koff = dissociation rate, kint = internalization/degradation rate of complex,
    kon = association rate. Kss ≥ Kd by definition since kint ≥ 0. -/
noncomputable def tmddKss (koff kint kon : ℝ) : ℝ :=
  (koff + kint) / kon

/-- Dissociation constant: Kd = koff / kon. -/
noncomputable def tmddKd (koff kon : ℝ) : ℝ :=
  koff / kon

/-- Target (receptor) occupancy under QSS: fraction of receptors bound.
    θ = L / (Kss + L), where L = free drug concentration. -/
noncomputable def targetOccupancy (L Kss : ℝ) : ℝ :=
  L / (Kss + L)

/-- Bound drug concentration under QSS: RL = Rtot × L / (Kss + L).
    Rtot = total receptor concentration. -/
noncomputable def boundDrug (L Kss Rtot : ℝ) : ℝ :=
  Rtot * L / (Kss + L)

/-- Free drug fraction: fraction of total drug that is unbound to target.
    f_free = Kss / (Kss + L) when considering only target binding.
    (Complement of occupancy from the drug's perspective at QSS.) -/
noncomputable def freeFraction (L Kss : ℝ) : ℝ :=
  Kss / (Kss + L)

/-- Target-mediated elimination rate (Michaelis-Menten form):
    Rate_tm = kint × Rtot × L / (Kss + L).
    This is the nonlinear clearance component. -/
noncomputable def tmddElimRate (kint Rtot L Kss : ℝ) : ℝ :=
  kint * Rtot * L / (Kss + L)

/-- Total clearance: linear clearance + target-mediated clearance.
    CL_total = CL_linear + kint × Rtot / (Kss + L).
    Expressed as clearance (rate/concentration). -/
noncomputable def totalClearance (CLlin kint Rtot L Kss : ℝ) : ℝ :=
  CLlin + kint * Rtot / (Kss + L)

-- ============================================================
-- Theorem 1: Kss ≥ Kd (QSS constant exceeds dissociation constant)
-- Because kint ≥ 0 adds to koff in the numerator.
-- ============================================================

theorem kss_ge_kd (koff kint kon : ℝ) (_hkoff : koff ≥ 0) (hkint : kint ≥ 0) (hkon : kon > 0) :
    tmddKss koff kint kon ≥ tmddKd koff kon := by
  unfold tmddKss tmddKd
  apply div_le_div_of_nonneg_right _ (le_of_lt hkon)
  linarith

-- ============================================================
-- Theorem 2: Kss reduces to Kd when internalization rate is zero
-- (pure equilibrium binding)
-- ============================================================

theorem kss_eq_kd_no_internalization (koff kon : ℝ) (_hkon : kon > 0) :
    tmddKss koff 0 kon = tmddKd koff kon := by
  unfold tmddKss tmddKd
  simp

-- ============================================================
-- Theorem 3: Target occupancy is between 0 and 1 for positive inputs
-- ============================================================

theorem targetOccupancy_nonneg (L Kss : ℝ) (hL : L ≥ 0) (hKss : Kss > 0) :
    targetOccupancy L Kss ≥ 0 := by
  unfold targetOccupancy
  exact div_nonneg hL (by linarith)

theorem targetOccupancy_lt_one (L Kss : ℝ) (hL : L > 0) (hKss : Kss > 0) :
    targetOccupancy L Kss < 1 := by
  unfold targetOccupancy
  rw [div_lt_one (by linarith : Kss + L > 0)]
  linarith

-- ============================================================
-- Theorem 4: At L = Kss, target occupancy = 50%
-- (analogous to EC50 concept)
-- ============================================================

theorem occupancy_half_at_kss (Kss : ℝ) (hKss : Kss > 0) :
    targetOccupancy Kss Kss = 1 / 2 := by
  unfold targetOccupancy
  have hne : Kss + Kss ≠ 0 := by linarith
  field_simp
  linarith

-- ============================================================
-- Theorem 5: Higher drug concentration → higher target occupancy
-- (monotone increasing)
-- ============================================================

theorem occupancy_monotone (L₁ L₂ Kss : ℝ) (hL₁ : L₁ > 0) (_hL₂ : L₂ > 0)
    (hKss : Kss > 0) (hlt : L₁ < L₂) :
    targetOccupancy L₁ Kss < targetOccupancy L₂ Kss := by
  unfold targetOccupancy
  rw [div_lt_div_iff₀ (by linarith : Kss + L₁ > 0) (by linarith : Kss + L₂ > 0)]
  nlinarith

-- ============================================================
-- Theorem 6: Bound drug is bounded by total receptor concentration
-- (receptor saturation ceiling)
-- ============================================================

theorem boundDrug_le_Rtot (L Kss Rtot : ℝ) (hL : L ≥ 0) (hKss : Kss > 0) (hRtot : Rtot ≥ 0) :
    boundDrug L Kss Rtot ≤ Rtot := by
  unfold boundDrug
  rw [div_le_iff₀ (by linarith : Kss + L > 0)]
  nlinarith

-- ============================================================
-- Theorem 7: At zero drug concentration, no drug is bound
-- ============================================================

theorem boundDrug_zero (Kss Rtot : ℝ) (_hKss : Kss > 0) :
    boundDrug 0 Kss Rtot = 0 := by
  unfold boundDrug
  simp

-- ============================================================
-- Theorem 8: Free fraction + target occupancy = 1
-- (complementary fractions)
-- ============================================================

theorem free_plus_occupancy (L Kss : ℝ) (hKss : Kss > 0) (_hL : L ≥ 0) :
    freeFraction L Kss + targetOccupancy L Kss = 1 := by
  unfold freeFraction targetOccupancy
  have hne : Kss + L ≠ 0 := ne_of_gt (by linarith : Kss + L > 0)
  field_simp

-- ============================================================
-- Theorem 9: Free fraction decreases with drug concentration
-- (more drug → more binding → less free fraction)
-- ============================================================

theorem freeFraction_decreasing (L₁ L₂ Kss : ℝ) (hL₁ : L₁ ≥ 0) (_hL₂ : L₂ ≥ 0)
    (hKss : Kss > 0) (hlt : L₁ < L₂) :
    freeFraction L₂ Kss < freeFraction L₁ Kss := by
  unfold freeFraction
  exact div_lt_div_of_pos_left hKss (by linarith : Kss + L₁ > 0) (by linarith)

-- ============================================================
-- Theorem 10: TMDD elimination rate is bounded by kint × Rtot
-- (maximal target-mediated clearance rate at full saturation)
-- ============================================================

theorem tmddElimRate_le_max (kint Rtot L Kss : ℝ) (hkint : kint ≥ 0)
    (hRtot : Rtot ≥ 0) (hL : L ≥ 0) (hKss : Kss > 0) :
    tmddElimRate kint Rtot L Kss ≤ kint * Rtot := by
  unfold tmddElimRate
  rw [div_le_iff₀ (by linarith : Kss + L > 0)]
  nlinarith [mul_nonneg hkint hRtot]

-- ============================================================
-- Theorem 11: Total clearance decreases with drug concentration
-- (nonlinear component diminishes as targets saturate)
-- ============================================================

theorem totalClearance_decreasing (CLlin kint Rtot L₁ L₂ Kss : ℝ)
    (hkint : kint > 0) (hRtot : Rtot > 0) (hL₁ : L₁ ≥ 0) (_hL₂ : L₂ ≥ 0)
    (hKss : Kss > 0) (hlt : L₁ < L₂) :
    totalClearance CLlin kint Rtot L₂ Kss < totalClearance CLlin kint Rtot L₁ Kss := by
  unfold totalClearance
  have hprod : kint * Rtot > 0 := mul_pos hkint hRtot
  have h1 : Kss + L₁ > 0 := by linarith
  have h2 : Kss + L₂ > 0 := by linarith
  have : kint * Rtot / (Kss + L₂) < kint * Rtot / (Kss + L₁) :=
    div_lt_div_of_pos_left hprod h1 (by linarith)
  linarith

-- ============================================================
-- Theorem 12: TMDD elimination rate is nonneg
-- ============================================================

theorem tmddElimRate_nonneg (kint Rtot L Kss : ℝ) (hkint : kint ≥ 0)
    (hRtot : Rtot ≥ 0) (hL : L ≥ 0) (hKss : Kss > 0) :
    tmddElimRate kint Rtot L Kss ≥ 0 := by
  unfold tmddElimRate
  exact div_nonneg (mul_nonneg (mul_nonneg hkint hRtot) hL) (by linarith)
