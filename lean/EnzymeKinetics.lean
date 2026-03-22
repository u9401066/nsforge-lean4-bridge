import Mathlib.Tactic

/-!
# Experiment 032: Enzyme Inhibition & Induction

Formal verification of enzyme-mediated drug metabolism changes.

## Clinical Context
- CYP enzymes metabolize most anesthetic drugs
- Inhibitors (e.g., fluconazole, erythromycin) decrease CL_int → drug accumulation
- Inducers (e.g., rifampin, phenytoin) increase CL_int → subtherapeutic levels
- Competitive inhibition: CL_int_eff = CL_int / (1 + [I]/Ki)
- Time-dependent: induction takes days (protein synthesis), inhibition is rapid

## Model
  Competitive inhibition: CL_eff = CL / (1 + I/Ki)
  Fold induction: CL_eff = CL × fold
  Combined effect on well-stirred model
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Competitive inhibition: effective intrinsic clearance -/
noncomputable def inhibitedCL (CL_int I Ki : ℝ) : ℝ :=
  CL_int / (1 + I / Ki)

/-- Enzyme induction: fold increase in clearance -/
noncomputable def inducedCL (CL_int fold : ℝ) : ℝ := CL_int * fold

/-- Inhibition factor (the denominator) -/
noncomputable def inhibFactor (I Ki : ℝ) : ℝ := 1 + I / Ki

-- ============================================================
-- Theorem 1: Inhibition factor ≥ 1 (always slows metabolism)
-- ============================================================

theorem inhib_factor_ge_one (I Ki : ℝ) (hI : I ≥ 0) (hKi : Ki > 0) :
    inhibFactor I Ki ≥ 1 := by
  unfold inhibFactor
  have : I / Ki ≥ 0 := div_nonneg hI (le_of_lt hKi)
  linarith

-- ============================================================
-- Theorem 2: Inhibited CL ≤ original CL
-- ============================================================

theorem inhibited_le_original (CL_int I Ki : ℝ)
    (hCL : CL_int > 0) (hI : I ≥ 0) (hKi : Ki > 0) :
    inhibitedCL CL_int I Ki ≤ CL_int := by
  unfold inhibitedCL
  have hf : 1 + I / Ki ≥ 1 := by
    have : I / Ki ≥ 0 := div_nonneg hI (le_of_lt hKi)
    linarith
  have hf_pos : 1 + I / Ki > 0 := by linarith
  rw [div_le_iff₀ hf_pos]
  nlinarith

-- ============================================================
-- Theorem 3: Inhibited CL is positive
-- ============================================================

theorem inhibited_pos (CL_int I Ki : ℝ)
    (hCL : CL_int > 0) (hI : I ≥ 0) (hKi : Ki > 0) :
    inhibitedCL CL_int I Ki > 0 := by
  unfold inhibitedCL
  apply div_pos hCL
  have : I / Ki ≥ 0 := div_nonneg hI (le_of_lt hKi)
  linarith

-- ============================================================
-- Theorem 4: More inhibitor → less clearance
-- ============================================================

theorem more_inhibitor_less_CL (CL_int I₁ I₂ Ki : ℝ)
    (hCL : CL_int > 0) (hI₁ : I₁ ≥ 0) (hKi : Ki > 0)
    (h : I₁ < I₂) :
    inhibitedCL CL_int I₂ Ki < inhibitedCL CL_int I₁ Ki := by
  unfold inhibitedCL
  have hd₁ : I₁ / Ki ≥ 0 := div_nonneg hI₁ (le_of_lt hKi)
  have hd₂ : I₂ / Ki > I₁ / Ki := by
    exact div_lt_div_of_pos_right h hKi
  have hf₁ : 1 + I₁ / Ki > 0 := by linarith
  have hf₂ : 1 + I₂ / Ki > 0 := by linarith
  exact div_lt_div_of_pos_left hCL hf₁ (by linarith)

-- ============================================================
-- Theorem 5: No inhibitor → full clearance
-- ============================================================

theorem no_inhibitor_full_CL (CL_int Ki : ℝ) (hKi : Ki > 0) :
    inhibitedCL CL_int 0 Ki = CL_int := by
  unfold inhibitedCL
  simp [ne_of_gt hKi]

-- ============================================================
-- Theorem 6: Induction increases clearance
-- ============================================================

theorem induction_increases_CL (CL_int fold : ℝ)
    (hCL : CL_int > 0) (hfold : fold > 1) :
    inducedCL CL_int fold > CL_int := by
  unfold inducedCL
  nlinarith

-- ============================================================
-- Theorem 7: Induced CL is positive
-- ============================================================

theorem induced_pos (CL_int fold : ℝ)
    (hCL : CL_int > 0) (hfold : fold > 0) :
    inducedCL CL_int fold > 0 := by
  unfold inducedCL
  exact mul_pos hCL hfold

-- ============================================================
-- Theorem 8: Fold=1 → no change
-- ============================================================

theorem fold_one_no_change (CL_int : ℝ) :
    inducedCL CL_int 1 = CL_int := by
  unfold inducedCL; ring

-- ============================================================
-- Theorem 9: Inhibition and induction are opposing
-- If fold > 1 + I/Ki, induction wins
-- ============================================================

theorem induction_overcomes_inhibition (CL_int I Ki fold : ℝ)
    (hCL : CL_int > 0) (hI : I ≥ 0) (hKi : Ki > 0)
    (hfold : fold > 1 + I / Ki) :
    inducedCL (inhibitedCL CL_int I Ki) fold > CL_int := by
  simp only [inducedCL, inhibitedCL]
  have hd : I / Ki ≥ 0 := div_nonneg hI (le_of_lt hKi)
  have hf : 1 + I / Ki > 0 := by linarith
  rw [gt_iff_lt, ← sub_pos]
  have : CL_int / (1 + I / Ki) * fold - CL_int =
    CL_int * (fold / (1 + I / Ki) - 1) := by ring
  rw [this]
  apply mul_pos hCL
  rw [sub_pos, lt_div_iff₀ hf]
  linarith

-- ============================================================
-- Theorem 10: Higher Ki → less inhibition (lower affinity inhibitor)
-- ============================================================

theorem higher_Ki_less_inhibition (CL_int I Ki₁ Ki₂ : ℝ)
    (hCL : CL_int > 0) (hI : I > 0) (hKi₁ : Ki₁ > 0) (hKi₂ : Ki₂ > 0)
    (h : Ki₁ < Ki₂) :
    inhibitedCL CL_int I Ki₁ < inhibitedCL CL_int I Ki₂ := by
  unfold inhibitedCL
  have hIKi₁ : I / Ki₁ > I / Ki₂ := by
    exact div_lt_div_of_pos_left hI hKi₁ h
  have hd₁ : 1 + I / Ki₁ > 1 + I / Ki₂ := by linarith
  have hd₂_pos : 1 + I / Ki₂ > 0 := by
    have : I / Ki₂ > 0 := div_pos hI hKi₂
    linarith
  exact div_lt_div_of_pos_left hCL hd₂_pos hd₁
