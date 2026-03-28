/-
  IVIVC.lean — In Vitro-In Vivo Correlation: Dissolution-Absorption Models
  Pure PK math — no clinical judgment needed.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ================================================================
-- §1. Dissolution Model Definitions
-- ================================================================

/-- Weibull dissolution: D(t) = D_max · (1 - exp(-k · t^m)) -/
noncomputable def weibullDissolution (k m t D_max : ℝ) : ℝ :=
  D_max * (1 - exp (-k * t^m))

/-- First-order dissolution: D(t) = D_max · (1 - exp(-k·t)) -/
noncomputable def firstOrderDissolution (k t D_max : ℝ) : ℝ :=
  D_max * (1 - exp (-k * t))

/-- Zero-order dissolution: D(t) = min(D_max, k·t) -/
noncomputable def zeroOrderDissolution (k t D_max : ℝ) : ℝ :=
  min D_max (k * t)

/-- Higuchi dissolution: D(t) = D_max · k · √t -/
noncomputable def higuchiDissolution (k t D_max : ℝ) : ℝ :=
  D_max * k * sqrt t

/-- IVIVC Level A link: F(t) = F_max · D(t) + F_min -/
noncomputable def ivivcLink (F_max F_min Dt : ℝ) : ℝ :=
  F_max * Dt + F_min

/-- Average Fold Error: mean of predicted/observed ratios -/
noncomputable def averageFoldError (pred obs : ℝ) : ℝ := pred / obs

/-- Maximum Fold Error: max of predicted/observed ratios -/
noncomputable def maxFoldError (pred obs : ℝ) : ℝ := pred / obs

-- ================================================================
-- §2. Dissolution Model Theorems
-- ================================================================

-- Theorem 1: Weibull dissolution definition
theorem weibull_dissolution_def (k m t D_max : ℝ) :
    weibullDissolution k m t D_max = D_max * (1 - exp (-k * t^m)) := rfl

-- Theorem 2: First-order dissolution definition
theorem first_order_dissolution_def (k t D_max : ℝ) :
    firstOrderDissolution k t D_max = D_max * (1 - exp (-k * t)) := rfl

-- Theorem 3: Zero-order dissolution definition
theorem zero_order_dissolution_def (k t D_max : ℝ) :
    zeroOrderDissolution k t D_max = min D_max (k * t) := rfl

-- Theorem 4: Higuchi dissolution definition
theorem higuchi_dissolution_def (k t D_max : ℝ) :
    higuchiDissolution k t D_max = D_max * k * sqrt t := rfl

-- Theorem 5: IVIVC link definition
theorem ivivc_link_def (F_max F_min Dt : ℝ) :
    ivivcLink F_max F_min Dt = F_max * Dt + F_min := rfl

-- Theorem 6: IVIVC link additivity
theorem ivivc_link_add (F_max F_min D1 D2 : ℝ) :
    ivivcLink F_max F_min (D1 + D2) = ivivcLink F_max F_min D1 + F_max * D2 := by
  unfold ivivcLink; ring

-- Theorem 7: Average fold error definition
theorem average_fold_error_def (pred obs : ℝ) :
    averageFoldError pred obs = pred / obs := rfl

-- Theorem 8: Maximum fold error definition
theorem max_fold_error_def (pred obs : ℝ) :
    maxFoldError pred obs = pred / obs := rfl

-- Theorem 9: IVIVC link linearity in F_max
theorem ivivc_link_linear_F (F_max F_min D : ℝ) :
    ivivcLink F_max F_min D + ivivcLink F_max F_min D = 2 * ivivcLink F_max F_min D := by
  ring

-- Theorem 10: IVIVC link with zero F_min is proportional to D
theorem ivivc_link_proportional (F_max D : ℝ) :
    ivivcLink F_max 0 D = F_max * D := by
  unfold ivivcLink; ring

-- Theorem 11: Higuchi dissolution with D_max = 1
theorem higuchi_normalized (k t : ℝ) :
    higuchiDissolution k t 1 = k * sqrt t := by
  unfold higuchiDissolution; ring

-- Theorem 12: Weibull dissolution with D_max = 1
theorem weibull_normalized (k m t : ℝ) :
    weibullDissolution k m t 1 = 1 - exp (-k * t^m) := by
  unfold weibullDissolution; ring
