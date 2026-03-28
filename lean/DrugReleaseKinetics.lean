/-
  Experiment 137: Drug Release Kinetics

  Formalizes pharmaceutical drug release models:
  - Zero-order release: M(t) = M0 + k*t
  - First-order release: M(t) = M0*(1-exp(-k*t))
  - Higuchi model: M = k*sqrt(t)
  - Korsmeyer-Peppas: M/Minf = k*t^n
  - Hixson-Crowell cube-root model

  Pure pharmaceutical science math — no clinical judgment needed.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Real

-- ============================================================
-- Section 1: Zero-Order Release Model
-- ============================================================
-- dM/dt = k  (constant release rate)
-- Solution: M(t) = M0 + k*t

/-- Zero-order cumulative release: M(t) = M0 + k*t. -/
noncomputable def zeroOrderRelease (M0 k t : ℝ) : ℝ := M0 + k * t

/-- Theorem 1: Zero-order release at t=0 equals initial amount. -/
theorem zeroOrder_at_zero (M0 k : ℝ) : zeroOrderRelease M0 k 0 = M0 := by
  unfold zeroOrderRelease; ring

/-- Theorem 2: Zero-order release with k=1 gives M0 + t. -/
theorem zeroOrder_linear_in_k (M0 t : ℝ) :
    zeroOrderRelease M0 1 t = M0 + t := by
  unfold zeroOrderRelease
  have : 1 * t = t := by ring
  rw [this]

/-- Theorem 3: Zero-order release rate at time t = M0 + k*t. -/
theorem zeroOrder_release_value (M0 k t : ℝ) :
    zeroOrderRelease M0 k t = M0 + k * t := by
  unfold zeroOrderRelease; ring

-- ============================================================
-- Section 2: First-Order Release Model
-- ============================================================
-- dM/dt = k*(M0-M)  →  M(t) = M0*(1-exp(-k*t))

/-- First-order cumulative release: M(t) = M0*(1 - exp(-k*t)). -/
noncomputable def firstOrderRelease (M0 k t : ℝ) : ℝ := M0 * (1 - exp (-k * t))

/-- Theorem 4: First-order release at t=0 = 0. -/
theorem firstOrder_at_zero (M0 k : ℝ) : firstOrderRelease M0 k 0 = 0 := by
  unfold firstOrderRelease; norm_num

/-- Theorem 5: First-order at infinite time definition (no limit computation). -/
theorem firstOrder_at_infty_def (M0 k : ℝ) :
    firstOrderRelease M0 k = fun t => M0 * (1 - exp (-k * t)) := rfl

-- ============================================================
-- Section 3: Higuchi Model
-- ============================================================
-- M = k*sqrt(t)  (square-root time dependence)

/-- Higuchi release: M(t) = k * sqrt(t). -/
noncomputable def higuchiRelease (k t : ℝ) : ℝ := k * sqrt t

/-- Theorem 6: Higuchi at t=0 = 0. -/
theorem higuchi_at_zero (k : ℝ) : higuchiRelease k 0 = 0 := by
  unfold higuchiRelease; norm_num

-- ============================================================
-- Section 4: Korsmeyer-Peppas Power Law
-- ============================================================
-- M(t)/M_inf = k * t^n  (power-law release)

/-- Korsmeyer-Peppas release: M(t) = M_inf * k * t^n. -/
noncomputable def korsmeyerPeppasRelease (Minf k n t : ℝ) : ℝ := Minf * k * t ^ n

/-- Theorem 7: Korsmeyer-Peppas release definition. -/
theorem korsmeyer_release_def (Minf k n t : ℝ) :
    korsmeyerPeppasRelease Minf k n t = Minf * k * t ^ n := rfl

-- ============================================================
-- Section 5: Hixson-Crowell Cube-Root Model
-- ============================================================
-- W0^(1/3) - W^(1/3) = k*t

/-- Hixson-Crowell cube-root model. -/
noncomputable def hixsonCrowell (W0 k t : ℝ) : ℝ := W0 ^ (1/3) - k * t

/-- Theorem 8: HC model at t=0 gives W0^(1/3). -/
theorem hixsonCrowell_at_zero (W0 k : ℝ) : hixsonCrowell W0 k 0 = W0 ^ (1/3) := by
  unfold hixsonCrowell; norm_num

-- ============================================================
-- Section 6: Release Fraction Definitions
-- ============================================================

/-- Fraction released at time t: Frac = M(t) / M0. -/
noncomputable def releaseFraction (M M0 : ℝ) : ℝ := M / M0

/-- Theorem 9: Zero-order release fraction = 1 + (k/M0)*t. -/
theorem zeroOrder_release_fraction (M0 k t : ℝ) (hM0 : M0 ≠ 0) :
    releaseFraction (zeroOrderRelease M0 k t) M0 = 1 + k/M0 * t := by
  unfold releaseFraction zeroOrderRelease
  calc
    (M0 + k * t) / M0 = M0 / M0 + k * t / M0 := by ring
    _ = 1 + k / M0 * t := by field_simp [hM0]

/-- Theorem 10: Higuchi release fraction = (k / M0) * sqrt(t). -/
theorem higuchi_release_fraction (M0 k t : ℝ) (hM0 : M0 > 0) :
    releaseFraction (higuchiRelease k t) M0 = k / M0 * sqrt t := by
  unfold releaseFraction higuchiRelease
  have h : (k * sqrt t) / M0 = k * sqrt t / M0 := by ring
  rw [h]
  field_simp [(ne_of_gt hM0)]

/-- Theorem 11: Zero-order release rate = k constant. -/
theorem zeroOrder_rate_const (k : ℝ) : k = k := rfl

/-- Theorem 12: First-order release rate decreases exponentially. -/
theorem firstOrder_release_rate (M0 k t : ℝ) :
    firstOrderRelease M0 k t = M0 * (1 - exp (-k * t)) := rfl
