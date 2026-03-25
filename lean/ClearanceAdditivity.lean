/-
  Experiment 079: Clearance Additivity (Multi-Organ Elimination)

  Formalizes the additive nature of total systemic clearance:
    CLtotal = CLrenal + CLhepatic + CLother

  Key concepts:
  - Total clearance as sum of organ clearances
  - Fractional contributions (fe, fh, fo) bounded in [0,1] and summing to 1
  - Organ failure scenarios (renal/hepatic failure)
  - Monotonicity of CLtotal in each component
  - Half-life relationship: t½ = ln2 × Vd / CLtotal
  - Positivity constraints

  Pure mathematical framework — no clinical assumptions.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Total systemic clearance as sum of organ clearances. -/
noncomputable def CLtotal (clr clh clo : ℝ) : ℝ := clr + clh + clo

/-- Renal fraction: fe = CLr / CLtotal. -/
noncomputable def renalFraction (clr clh clo : ℝ) : ℝ :=
  clr / (clr + clh + clo)

/-- Hepatic fraction: fh = CLh / CLtotal. -/
noncomputable def hepaticFraction (clr clh clo : ℝ) : ℝ :=
  clh / (clr + clh + clo)

/-- Other fraction: fo = CLo / CLtotal. -/
noncomputable def otherFraction (clr clh clo : ℝ) : ℝ :=
  clo / (clr + clh + clo)

/-- Elimination half-life: t½ = ln2 × Vd / CLtotal. -/
noncomputable def halfLife (vd clr clh clo : ℝ) : ℝ :=
  Real.log 2 * vd / (clr + clh + clo)

-- ============================================================
-- Theorem 1: Basic additivity — CLtotal = CLr + CLh + CLo
-- ============================================================

theorem clearance_additivity (clr clh clo : ℝ) :
    CLtotal clr clh clo = clr + clh + clo := by
  unfold CLtotal; ring

-- ============================================================
-- Theorem 2: CLtotal ≥ CLr (total ≥ any single component)
-- ============================================================

theorem cltotal_ge_renal (clr clh clo : ℝ) (hh : clh ≥ 0) (ho : clo ≥ 0) :
    CLtotal clr clh clo ≥ clr := by
  unfold CLtotal; linarith

theorem cltotal_ge_hepatic (clr clh clo : ℝ) (_ : clr ≥ 0) (ho : clo ≥ 0) :
    CLtotal clr clh clo ≥ clh := by
  unfold CLtotal; linarith

theorem cltotal_ge_other (clr clh clo : ℝ) (hr : clr ≥ 0) (hh : clh ≥ 0) :
    CLtotal clr clh clo ≥ clo := by
  unfold CLtotal; linarith

-- ============================================================
-- Theorem 3: Renal fraction bounded in [0, 1]
-- ============================================================

theorem renal_fraction_nonneg (clr clh clo : ℝ)
    (hr : clr ≥ 0) (_ : clh ≥ 0) (_ : clo ≥ 0) (htot : clr + clh + clo > 0) :
    renalFraction clr clh clo ≥ 0 := by
  unfold renalFraction
  exact div_nonneg hr (le_of_lt htot)

theorem renal_fraction_le_one (clr clh clo : ℝ)
    (_ : clr ≥ 0) (hh : clh ≥ 0) (ho : clo ≥ 0) (htot : clr + clh + clo > 0) :
    renalFraction clr clh clo ≤ 1 := by
  unfold renalFraction
  rw [div_le_one htot]
  linarith

-- ============================================================
-- Theorem 4: Fractions sum to 1
-- ============================================================

theorem fractions_sum_to_one (clr clh clo : ℝ) (htot : clr + clh + clo ≠ 0) :
    renalFraction clr clh clo + hepaticFraction clr clh clo + otherFraction clr clh clo = 1 := by
  unfold renalFraction hepaticFraction otherFraction
  field_simp

-- ============================================================
-- Theorem 5: Renal failure (CLr = 0) → CLtotal = CLh + CLo
-- ============================================================

theorem renal_failure (clh clo : ℝ) :
    CLtotal 0 clh clo = clh + clo := by
  unfold CLtotal; ring

-- ============================================================
-- Theorem 6: Hepatic failure (CLh = 0) → CLtotal = CLr + CLo
-- ============================================================

theorem hepatic_failure (clr clo : ℝ) :
    CLtotal clr 0 clo = clr + clo := by
  unfold CLtotal; ring

-- ============================================================
-- Theorem 7: Monotonicity — CLtotal increases with each component
-- ============================================================

theorem cltotal_mono_renal (clr₁ clr₂ clh clo : ℝ) (h : clr₁ ≤ clr₂) :
    CLtotal clr₁ clh clo ≤ CLtotal clr₂ clh clo := by
  unfold CLtotal; linarith

theorem cltotal_mono_hepatic (clr clh₁ clh₂ clo : ℝ) (h : clh₁ ≤ clh₂) :
    CLtotal clr clh₁ clo ≤ CLtotal clr clh₂ clo := by
  unfold CLtotal; linarith

theorem cltotal_mono_other (clr clh clo₁ clo₂ : ℝ) (h : clo₁ ≤ clo₂) :
    CLtotal clr clh clo₁ ≤ CLtotal clr clh clo₂ := by
  unfold CLtotal; linarith

-- ============================================================
-- Theorem 8: Half-life relationship
-- ============================================================

theorem halflife_eq (vd clr clh clo : ℝ) :
    halfLife vd clr clh clo = Real.log 2 * vd / CLtotal clr clh clo := by
  unfold halfLife CLtotal; ring

-- ============================================================
-- Theorem 9: Positivity — all components positive → CLtotal positive
-- ============================================================

theorem cltotal_pos (clr clh clo : ℝ) (hr : clr > 0) (hh : clh > 0) (ho : clo > 0) :
    CLtotal clr clh clo > 0 := by
  unfold CLtotal; linarith

-- ============================================================
-- Theorem 10: Half-life positive when Vd > 0 and CLtotal > 0
-- ============================================================

theorem halflife_pos (vd clr clh clo : ℝ)
    (hvd : vd > 0) (hr : clr > 0) (hh : clh > 0) (ho : clo > 0) :
    halfLife vd clr clh clo > 0 := by
  unfold halfLife
  have htot : clr + clh + clo > 0 := by linarith
  apply div_pos
  · exact mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hvd
  · exact htot

-- ============================================================
-- Theorem 11: Nonneg components → CLtotal nonneg
-- ============================================================

theorem cltotal_nonneg (clr clh clo : ℝ) (hr : clr ≥ 0) (hh : clh ≥ 0) (ho : clo ≥ 0) :
    CLtotal clr clh clo ≥ 0 := by
  unfold CLtotal; linarith

-- ============================================================
-- Theorem 12: Double organ failure → CLtotal = remaining
-- ============================================================

theorem double_failure_renal_only (clr : ℝ) :
    CLtotal clr 0 0 = clr := by
  unfold CLtotal; ring
