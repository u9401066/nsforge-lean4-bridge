/-
  Experiment 107: Time-Varying Clearance
  =======================================
  Formalizes clearance changes over time in pharmacokinetics:
  - Enzyme autoinduction: CL increases monotonically over time
  - Critical illness: augmented renal clearance (ARC)
  - ECMO: volume expansion effect on Vd
  - Time-varying half-life and dose adjustment

  Pure mathematical framework — no clinical assumptions.
-/

import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Autoinduction clearance model: CL(t) = CL₀ + (CL_max - CL₀) × (1 - exp(-k_ind × t)).
    CL₀ is baseline clearance, CL_max is maximal induced clearance,
    k_ind is the induction rate constant. -/
noncomputable def autoinductionCL (CL₀ CL_max k_ind t : ℝ) : ℝ :=
  CL₀ + (CL_max - CL₀) * (1 - Real.exp (-k_ind * t))

/-- Volume of distribution under ECMO with volume expansion:
    Vd_ecmo = Vd_base + ΔV_circuit. -/
noncomputable def ecmoVd (Vd_base ΔV_circuit : ℝ) : ℝ :=
  Vd_base + ΔV_circuit

/-- Time-varying half-life: t½(t) = ln2 × Vd / CL(t). -/
noncomputable def timeVaryingHalfLife (Vd CL_t : ℝ) : ℝ :=
  Real.log 2 * Vd / CL_t

/-- Augmented renal clearance model in critical illness:
    CL_arc = CL_base × augmentation_factor, where factor > 1. -/
noncomputable def augmentedCL (CL_base factor : ℝ) : ℝ :=
  CL_base * factor

/-- Steady-state induced clearance (t → ∞ limit). -/
noncomputable def steadyStateCL (CL_max : ℝ) : ℝ :=
  CL_max

-- ============================================================
-- Theorem 1: Autoinduction CL at t = 0 equals baseline CL₀
-- ============================================================

theorem autoinduction_at_zero (CL₀ CL_max k_ind : ℝ) :
    autoinductionCL CL₀ CL_max k_ind 0 = CL₀ := by
  unfold autoinductionCL
  simp [mul_zero, Real.exp_zero]

-- ============================================================
-- Theorem 2: Autoinduction CL is monotonically increasing
-- ============================================================

theorem autoinduction_monotone (CL₀ CL_max k_ind t₁ t₂ : ℝ)
    (hcl : CL_max > CL₀) (hk : k_ind > 0) (ht : t₁ < t₂) :
    autoinductionCL CL₀ CL_max k_ind t₁ < autoinductionCL CL₀ CL_max k_ind t₂ := by
  unfold autoinductionCL
  have hdiff : CL_max - CL₀ > 0 := by linarith
  have hexp : Real.exp (-k_ind * t₂) < Real.exp (-k_ind * t₁) := by
    exact Real.exp_strictMono (by nlinarith)
  have h1 : 1 - Real.exp (-k_ind * t₂) > 1 - Real.exp (-k_ind * t₁) := by linarith
  linarith [mul_lt_mul_of_pos_left h1 hdiff]

-- ============================================================
-- Theorem 3: Initial CL < Induced CL for t > 0
-- ============================================================

theorem initial_lt_induced (CL₀ CL_max k_ind t : ℝ)
    (hcl : CL_max > CL₀) (hk : k_ind > 0) (ht : t > 0) :
    CL₀ < autoinductionCL CL₀ CL_max k_ind t := by
  have h0 := autoinduction_at_zero CL₀ CL_max k_ind
  calc CL₀ = autoinductionCL CL₀ CL_max k_ind 0 := h0.symm
    _ < autoinductionCL CL₀ CL_max k_ind t :=
        autoinduction_monotone CL₀ CL_max k_ind 0 t hcl hk ht

-- ============================================================
-- Theorem 4: Autoinduction CL is always bounded above by CL_max
-- ============================================================

theorem autoinduction_le_max (CL₀ CL_max k_ind t : ℝ)
    (hcl : CL_max ≥ CL₀) (_hk : k_ind > 0) :
    autoinductionCL CL₀ CL_max k_ind t ≤ CL_max := by
  unfold autoinductionCL
  have hdiff : CL_max - CL₀ ≥ 0 := by linarith
  have hexp : Real.exp (-k_ind * t) > 0 := Real.exp_pos _
  have h1 : 1 - Real.exp (-k_ind * t) ≤ 1 := by linarith
  have h2 : (CL_max - CL₀) * (1 - Real.exp (-k_ind * t)) ≤ CL_max - CL₀ := by
    exact mul_le_of_le_one_right hdiff h1
  linarith

-- ============================================================
-- Theorem 5: ECMO volume expansion increases Vd
-- ============================================================

theorem ecmo_vd_gt_base (Vd_base ΔV_circuit : ℝ)
    (hΔV : ΔV_circuit > 0) :
    ecmoVd Vd_base ΔV_circuit > Vd_base := by
  unfold ecmoVd; linarith

-- ============================================================
-- Theorem 6: Augmented renal clearance exceeds baseline
-- ============================================================

theorem arc_exceeds_baseline (CL_base factor : ℝ)
    (hcl : CL_base > 0) (hf : factor > 1) :
    augmentedCL CL_base factor > CL_base := by
  unfold augmentedCL
  nlinarith

-- ============================================================
-- Theorem 7: Time-varying half-life decreases as CL increases
-- ============================================================

theorem halflife_decreases_with_cl (Vd CL₁ CL₂ : ℝ)
    (hVd : Vd > 0) (hCL₁ : CL₁ > 0) (_hCL₂ : CL₂ > 0)
    (hcl : CL₁ < CL₂) :
    timeVaryingHalfLife Vd CL₂ < timeVaryingHalfLife Vd CL₁ := by
  unfold timeVaryingHalfLife
  have hln2 : Real.log 2 > 0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnum : Real.log 2 * Vd > 0 := mul_pos hln2 hVd
  exact div_lt_div_of_pos_left hnum hCL₁ hcl

-- ============================================================
-- Theorem 8: Dose adjustment proportionality —
--   dose₂ / dose₁ = CL₂ / CL₁ for same target Css
-- ============================================================

theorem dose_adjustment_proportionality (CL₁ CL₂ Css : ℝ)
    (_hCL₁ : CL₁ > 0) (hCss : Css > 0) :
    (CL₂ * Css) / (CL₁ * Css) = CL₂ / CL₁ := by
  rw [mul_div_mul_right _ _ (ne_of_gt hCss)]

-- ============================================================
-- Theorem 9: Steady-state induction —
--   autoinductionCL converges above CL₀
-- ============================================================

theorem steady_state_above_baseline (CL₀ CL_max k_ind t : ℝ)
    (hcl : CL_max > CL₀) (hk : k_ind > 0) (ht : t > 0) :
    autoinductionCL CL₀ CL_max k_ind t > CL₀ := by
  exact initial_lt_induced CL₀ CL_max k_ind t hcl hk ht

-- ============================================================
-- Theorem 10: ECMO Vd expansion decreases concentration —
--   C = Amount / Vd, so larger Vd means lower C
-- ============================================================

theorem ecmo_dilution (Amount Vd_base ΔV_circuit : ℝ)
    (hA : Amount > 0) (hVd : Vd_base > 0) (hΔV : ΔV_circuit > 0) :
    Amount / ecmoVd Vd_base ΔV_circuit < Amount / Vd_base := by
  unfold ecmoVd
  apply div_lt_div_of_pos_left hA (by linarith) (by linarith)

-- ============================================================
-- Theorem 11: Half-life is positive when CL and Vd are positive
-- ============================================================

theorem halflife_positive (Vd CL_t : ℝ)
    (hVd : Vd > 0) (hCL : CL_t > 0) :
    timeVaryingHalfLife Vd CL_t > 0 := by
  unfold timeVaryingHalfLife
  apply div_pos
  · exact mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hVd
  · exact hCL

-- ============================================================
-- Theorem 12: Autoinduction CL positive for t ≥ 0
-- ============================================================

theorem autoinduction_positive (CL₀ CL_max k_ind t : ℝ)
    (hCL₀ : CL₀ > 0) (hcl : CL_max > CL₀) (hk : k_ind > 0) (ht : t ≥ 0) :
    autoinductionCL CL₀ CL_max k_ind t > 0 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [autoinduction_at_zero]; exact hCL₀
  · linarith [initial_lt_induced CL₀ CL_max k_ind t hcl hk htpos]
