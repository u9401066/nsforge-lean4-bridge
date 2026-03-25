/-
  TherapeuticWindow.lean — Therapeutic Window Optimization

  Formalizes the mathematical basis of therapeutic window optimization:
  - MEC (Minimum Effective Concentration) and MTC (Maximum Tolerable Concentration)
  - Therapeutic window [MEC, MTC] and its properties
  - Therapeutic index TI = MTC / MEC
  - Toxic exposure above MTC, subtherapeutic deficit below MEC
  - Fraction of time in therapeutic range
  - AUC above MEC as efficacy surrogate
  - Therapeutic margin (distance to nearest window boundary)

  Clinical relevance:
  - Maximizing time-in-window is the primary goal of TCI dosing
  - Narrow therapeutic index drugs (e.g., phenytoin, digoxin, theophylline)
    require precise concentration control
  - AUC above MEC correlates with antimicrobial efficacy (aminoglycosides)
  - Minimizing toxic exposure reduces adverse drug reactions
  - Fraction of time in therapeutic range is a key quality metric in TDM
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- A concentration C is in the therapeutic window [MEC, MTC]. -/
def inTherapeuticWindow (MEC MTC C : ℝ) : Prop :=
  MEC ≤ C ∧ C ≤ MTC

/-- Width of the therapeutic window: MTC - MEC. -/
noncomputable def therapeuticWidth (MEC MTC : ℝ) : ℝ := MTC - MEC

/-- Therapeutic index: TI = MTC / MEC.
    Narrow TI (< 2–3) requires careful dosing;
    wide TI allows more dosing flexibility. -/
noncomputable def therapeuticIndex (MEC MTC : ℝ) : ℝ := MTC / MEC

/-- Toxic exposure above MTC: max(C - MTC, 0).
    Represents the instantaneous overshoot into toxic range. -/
noncomputable def toxicExposure (MTC C : ℝ) : ℝ := max (C - MTC) 0

/-- Subtherapeutic deficit below MEC: max(MEC - C, 0).
    Represents the instantaneous shortfall from effective range. -/
noncomputable def subtherapeuticDeficit (MEC C : ℝ) : ℝ := max (MEC - C) 0

/-- Therapeutic margin: min distance to the nearest window boundary.
    Higher margin means the concentration is more centered in the window. -/
noncomputable def therapeuticMargin (MEC MTC C : ℝ) : ℝ :=
  min (C - MEC) (MTC - C)

/-- Midpoint of the therapeutic window: (MEC + MTC) / 2. -/
noncomputable def windowMidpoint (MEC MTC : ℝ) : ℝ := (MEC + MTC) / 2

/-- Fraction of time in therapeutic range: timeInWindow / totalTime.
    A key quality metric in therapeutic drug monitoring (TDM). -/
noncomputable def fractionInRange (timeInWindow totalTime : ℝ) : ℝ :=
  timeInWindow / totalTime

/-- AUC above MEC approximation: max((C_avg - MEC) × duration, 0).
    Used as an efficacy surrogate for concentration-dependent drugs. -/
noncomputable def aucAboveMEC (C_avg MEC duration : ℝ) : ℝ :=
  max ((C_avg - MEC) * duration) 0

-- ============================================================
-- Theorem 1: MEC is in its own therapeutic window when MEC ≤ MTC
-- ============================================================

theorem window_contains_MEC (MEC MTC : ℝ) (h : MEC ≤ MTC) :
    inTherapeuticWindow MEC MTC MEC :=
  ⟨le_refl MEC, h⟩

-- ============================================================
-- Theorem 2: Therapeutic width is positive for a valid window
-- ============================================================

theorem therapeuticWidth_pos (MEC MTC : ℝ) (h : MEC < MTC) :
    therapeuticWidth MEC MTC > 0 := by
  unfold therapeuticWidth
  linarith

-- ============================================================
-- Theorem 3: Therapeutic index > 1 when 0 < MEC < MTC
-- ============================================================

theorem therapeuticIndex_gt_one (MEC MTC : ℝ)
    (hMEC : MEC > 0) (hlt : MEC < MTC) :
    therapeuticIndex MEC MTC > 1 := by
  unfold therapeuticIndex
  rw [gt_iff_lt, ← sub_pos]
  have : MTC / MEC - 1 = (MTC - MEC) / MEC := by field_simp
  rw [this]
  exact div_pos (by linarith) hMEC

-- ============================================================
-- Theorem 4: In-window concentration has zero toxic exposure
-- ============================================================

theorem inWindow_toxicExposure_zero (MEC MTC C : ℝ)
    (h : inTherapeuticWindow MEC MTC C) :
    toxicExposure MTC C = 0 := by
  unfold toxicExposure
  exact max_eq_right (by linarith [h.2])

-- ============================================================
-- Theorem 5: In-window concentration has zero subtherapeutic deficit
-- ============================================================

theorem inWindow_deficit_zero (MEC MTC C : ℝ)
    (h : inTherapeuticWindow MEC MTC C) :
    subtherapeuticDeficit MEC C = 0 := by
  unfold subtherapeuticDeficit
  exact max_eq_right (by linarith [h.1])

-- ============================================================
-- Theorem 6: Fraction in range ≤ 1 when timeInWindow ≤ totalTime
-- ============================================================

theorem fractionInRange_le_one (tW tT : ℝ)
    (htT : tT > 0) (h_le : tW ≤ tT) :
    fractionInRange tW tT ≤ 1 := by
  unfold fractionInRange
  exact div_le_one_of_le₀ h_le (le_of_lt htT)

-- ============================================================
-- Theorem 7: Midpoint of the window is in the therapeutic window
-- ============================================================

theorem midpoint_inWindow (MEC MTC : ℝ) (h : MEC ≤ MTC) :
    inTherapeuticWindow MEC MTC (windowMidpoint MEC MTC) := by
  unfold inTherapeuticWindow windowMidpoint
  constructor <;> linarith

-- ============================================================
-- Theorem 8: Width is monotonically increasing in MTC
-- ============================================================

theorem width_monotone_MTC (MEC MTC₁ MTC₂ : ℝ) (h : MTC₁ < MTC₂) :
    therapeuticWidth MEC MTC₁ < therapeuticWidth MEC MTC₂ := by
  unfold therapeuticWidth
  linarith

-- ============================================================
-- Theorem 9: Therapeutic index is monotonically increasing in MTC
-- ============================================================

theorem index_monotone_MTC (MEC MTC₁ MTC₂ : ℝ)
    (hMEC : MEC > 0) (hlt : MTC₁ < MTC₂) :
    therapeuticIndex MEC MTC₁ < therapeuticIndex MEC MTC₂ := by
  unfold therapeuticIndex
  exact div_lt_div_of_pos_right hlt hMEC

-- ============================================================
-- Theorem 10: In-window concentration has non-negative margin
-- ============================================================

theorem inWindow_margin_nonneg (MEC MTC C : ℝ)
    (h : inTherapeuticWindow MEC MTC C) :
    therapeuticMargin MEC MTC C ≥ 0 := by
  unfold therapeuticMargin
  exact le_min (by linarith [h.1]) (by linarith [h.2])

-- ============================================================
-- Theorem 11: Therapeutic margin at midpoint equals half the width
-- ============================================================

theorem margin_at_midpoint (MEC MTC : ℝ) :
    therapeuticMargin MEC MTC (windowMidpoint MEC MTC) =
    therapeuticWidth MEC MTC / 2 := by
  unfold therapeuticMargin windowMidpoint therapeuticWidth
  have h1 : (MEC + MTC) / 2 - MEC = (MTC - MEC) / 2 := by ring
  have h2 : MTC - (MEC + MTC) / 2 = (MTC - MEC) / 2 := by ring
  rw [h1, h2, min_self]

-- ============================================================
-- Theorem 12: Toxic exposure is positive when above MTC
-- ============================================================

theorem toxicExposure_pos_above (MTC C : ℝ) (h : C > MTC) :
    toxicExposure MTC C > 0 := by
  unfold toxicExposure
  exact lt_max_of_lt_left (by linarith)
