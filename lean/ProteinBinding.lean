import Mathlib.Tactic

/-!
# Experiment 029: Protein Binding & Free Drug Fraction

Formal verification of protein binding effects on drug pharmacology.

## Clinical Context
- Most drugs bind to plasma proteins (albumin, α1-acid glycoprotein)
- Only FREE (unbound) drug is pharmacologically active
- fu = free fraction = unbound / total concentration
- Hypoalbuminemia (liver failure, critical illness) → ↑ fu → ↑ effect
- Displacement interactions: drug A displaces drug B → sudden ↑ free B
- Propofol ~98% bound, fentanyl ~84% bound, remifentanil ~70% bound

## Model
  C_free = fu × C_total
  C_bound = (1 - fu) × C_total
  Effect ∝ C_free (not C_total!)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Protein binding parameters -/
structure BindingParams where
  fu : ℝ        -- Free (unbound) fraction
  hfu_pos : fu > 0
  hfu_le : fu ≤ 1

/-- Free drug concentration -/
noncomputable def freeConc (fu C_total : ℝ) : ℝ := fu * C_total

/-- Bound drug concentration -/
noncomputable def boundConc (fu C_total : ℝ) : ℝ := (1 - fu) * C_total

/-- Apparent volume of distribution (increases with binding) -/
noncomputable def apparentVd (Vd_free fu : ℝ) : ℝ := Vd_free / fu

-- ============================================================
-- Theorem 1: Free + bound = total
-- ============================================================

theorem free_plus_bound (fu C_total : ℝ) :
    freeConc fu C_total + boundConc fu C_total = C_total := by
  unfold freeConc boundConc
  ring

-- ============================================================
-- Theorem 2: Free concentration is non-negative
-- ============================================================

theorem free_nonneg (b : BindingParams) (C : ℝ) (hC : C ≥ 0) :
    freeConc b.fu C ≥ 0 := by
  unfold freeConc
  exact mul_nonneg (le_of_lt b.hfu_pos) hC

-- ============================================================
-- Theorem 3: Free ≤ total (can't have more free than total)
-- ============================================================

theorem free_le_total (b : BindingParams) (C : ℝ) (hC : C ≥ 0) :
    freeConc b.fu C ≤ C := by
  unfold freeConc
  have : b.fu * C ≤ 1 * C := mul_le_mul_of_nonneg_right b.hfu_le hC
  linarith

-- ============================================================
-- Theorem 4: Higher fu → higher free concentration
-- ============================================================

theorem higher_fu_higher_free (fu₁ fu₂ C : ℝ)
    (hC : C > 0) (h : fu₁ < fu₂) :
    freeConc fu₁ C < freeConc fu₂ C := by
  unfold freeConc
  exact mul_lt_mul_of_pos_right h hC

-- ============================================================
-- Theorem 5: Bound fraction is complementary
-- ============================================================

theorem bound_complement (fu C : ℝ) (hC : C > 0) (hfu : fu > 0) (hfu1 : fu < 1) :
    boundConc fu C > 0 := by
  unfold boundConc
  exact mul_pos (by linarith) hC

-- ============================================================
-- Theorem 6: fu=1 → all drug is free (no binding)
-- ============================================================

theorem no_binding_all_free (C : ℝ) :
    freeConc 1 C = C := by
  unfold freeConc
  ring

-- ============================================================
-- Theorem 7: fu=1 → no bound drug
-- ============================================================

theorem no_binding_zero_bound (C : ℝ) :
    boundConc 1 C = 0 := by
  unfold boundConc
  ring

-- ============================================================
-- Theorem 8: Apparent Vd increases as fu decreases
-- ============================================================

theorem lower_fu_larger_vd (Vd fu₁ fu₂ : ℝ)
    (hVd : Vd > 0) (hfu₁ : fu₁ > 0) (hfu₂ : fu₂ > 0) (h : fu₁ < fu₂) :
    apparentVd Vd fu₂ < apparentVd Vd fu₁ := by
  unfold apparentVd
  exact div_lt_div_of_pos_left hVd hfu₁ h

-- ============================================================
-- Theorem 9: Same total conc, different binding → different effect
-- ============================================================

theorem binding_changes_effect (fu₁ fu₂ C : ℝ)
    (hC : C > 0) (hfu : fu₁ < fu₂) :
    freeConc fu₁ C < freeConc fu₂ C :=
  higher_fu_higher_free fu₁ fu₂ C hC hfu

-- ============================================================
-- Theorem 10: Free concentration scales linearly with total
-- ============================================================

theorem free_linear (fu C₁ C₂ : ℝ) (hfu : fu > 0) :
    freeConc fu (C₁ + C₂) = freeConc fu C₁ + freeConc fu C₂ := by
  unfold freeConc
  ring
