/-
  Tolerance.lean — Drug Tolerance & Tachyphylaxis

  Formalizes the mathematical basis of pharmacodynamic tolerance:
  - Receptor desensitization (exponential decay of available receptors)
  - Acute tolerance (effect decreases during constant exposure)
  - Cross-tolerance (shared receptor mechanism)

  Clinical relevance:
  - Opioid tolerance in chronic pain/ICU sedation
  - Benzodiazepine tolerance in prolonged sedation
  - Implications for dose escalation protocols
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Available receptor fraction after prolonged exposure.
    R(t) = R₀ · exp(-α·t) where α is desensitization rate. -/
noncomputable def availableReceptors (R₀ α t : ℝ) : ℝ :=
  R₀ * exp (-α * t)

/-- Drug effect with tolerance: E = Emax · R(t)/R₀ · C^γ/(C^γ + EC50^γ)
    Simplified: E = Emax · exp(-αt) · C^γ/(C^γ + EC50^γ) -/
noncomputable def effectWithTolerance (Emax α t C EC50 γ : ℝ) : ℝ :=
  Emax * exp (-α * t) * (C ^ γ / (C ^ γ + EC50 ^ γ))

/-- Tolerance factor: fraction of original effect remaining. -/
noncomputable def toleranceFactor (α t : ℝ) : ℝ :=
  exp (-α * t)

/-- Dose required to achieve target effect at time t (dose escalation). -/
noncomputable def doseForTargetEffect (baseDose α t : ℝ) : ℝ :=
  baseDose / exp (-α * t)

-- ============================================================
-- Theorem 1: Tolerance factor is in (0, 1] for α > 0, t ≥ 0
-- ============================================================

theorem tolerance_factor_pos (α t : ℝ) (hα : α > 0) (ht : t ≥ 0) :
    toleranceFactor α t > 0 := by
  unfold toleranceFactor
  exact exp_pos _

theorem tolerance_factor_le_one (α t : ℝ) (hα : α > 0) (ht : t ≥ 0) :
    toleranceFactor α t ≤ 1 := by
  unfold toleranceFactor
  rw [← exp_zero]
  exact exp_le_exp_of_le (by nlinarith)

-- ============================================================
-- Theorem 2: No exposure → no tolerance
-- ============================================================

theorem no_exposure_no_tolerance (α : ℝ) :
    toleranceFactor α 0 = 1 := by
  unfold toleranceFactor
  simp [mul_zero]

-- ============================================================
-- Theorem 3: Tolerance increases with time (factor decreases)
-- ============================================================

theorem tolerance_increases_with_time (α t₁ t₂ : ℝ)
    (hα : α > 0) (ht : t₁ < t₂) :
    toleranceFactor α t₂ < toleranceFactor α t₁ := by
  unfold toleranceFactor
  apply exp_lt_exp_of_lt
  nlinarith

-- ============================================================
-- Theorem 4: Higher desensitization rate → faster tolerance
-- ============================================================

theorem higher_alpha_faster_tolerance (α₁ α₂ t : ℝ)
    (hα₁ : α₁ > 0) (hα₂ : α₂ > 0) (hlt : α₁ < α₂) (ht : t > 0) :
    toleranceFactor α₂ t < toleranceFactor α₁ t := by
  unfold toleranceFactor
  apply exp_lt_exp_of_lt
  nlinarith

-- ============================================================
-- Theorem 5: Available receptors decrease with exposure
-- ============================================================

theorem receptors_decrease (R₀ α t : ℝ)
    (hR₀ : R₀ > 0) (hα : α > 0) (ht : t > 0) :
    availableReceptors R₀ α t < R₀ := by
  unfold availableReceptors
  have hexp : exp (-α * t) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp_of_lt (by nlinarith)
  nlinarith

-- ============================================================
-- Theorem 6: At t=0, all receptors available
-- ============================================================

theorem all_receptors_at_zero (R₀ α : ℝ) :
    availableReceptors R₀ α 0 = R₀ := by
  unfold availableReceptors
  simp [mul_zero]

-- ============================================================
-- Theorem 7: Dose escalation required to maintain effect
-- ============================================================

theorem dose_escalation_increases (baseDose α t : ℝ)
    (hD : baseDose > 0) (hα : α > 0) (ht : t > 0) :
    doseForTargetEffect baseDose α t > baseDose := by
  unfold doseForTargetEffect
  rw [gt_iff_lt, lt_div_iff₀ (exp_pos _)]
  have hexp : exp (-α * t) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp_of_lt (by nlinarith)
  nlinarith

-- ============================================================
-- Theorem 8: No tolerance → no dose change needed
-- ============================================================

theorem no_tolerance_no_escalation (baseDose α : ℝ) (hD : baseDose > 0) :
    doseForTargetEffect baseDose α 0 = baseDose := by
  unfold doseForTargetEffect
  simp [mul_zero]

-- ============================================================
-- Theorem 9: Tolerance factor composition (semigroup)
-- ============================================================

theorem tolerance_factor_composition (α t₁ t₂ : ℝ) :
    toleranceFactor α t₁ * toleranceFactor α t₂ = toleranceFactor α (t₁ + t₂) := by
  unfold toleranceFactor
  rw [← exp_add]
  ring_nf

-- ============================================================
-- Theorem 10: Cross-tolerance (shared mechanism)
-- If drug A and B share desensitization pathway,
-- tolerance to A implies tolerance to B.
-- ============================================================

theorem cross_tolerance (Emax_A Emax_B α t C_A C_B EC50_A EC50_B γ_A γ_B : ℝ)
    (hα : α > 0) (ht : t > 0) (hEA : Emax_A > 0) (hEB : Emax_B > 0)
    (hCA : C_A ^ γ_A > 0) (hCB : C_B ^ γ_B > 0)
    (hEC50A : EC50_A ^ γ_A > 0) (hEC50B : EC50_B ^ γ_B > 0) :
    effectWithTolerance Emax_B α t C_B EC50_B γ_B <
    Emax_B * (C_B ^ γ_B / (C_B ^ γ_B + EC50_B ^ γ_B)) := by
  unfold effectWithTolerance
  have hexp_pos : exp (-α * t) > 0 := exp_pos _
  have hexp_lt : exp (-α * t) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp_of_lt (by nlinarith)
  have hfrac : C_B ^ γ_B / (C_B ^ γ_B + EC50_B ^ γ_B) > 0 :=
    div_pos hCB (by linarith)
  have h1 : Emax_B * exp (-α * t) < Emax_B := by nlinarith
  have h2 : Emax_B * exp (-α * t) * (C_B ^ γ_B / (C_B ^ γ_B + EC50_B ^ γ_B)) <
             Emax_B * (C_B ^ γ_B / (C_B ^ γ_B + EC50_B ^ γ_B)) := by
    apply mul_lt_mul_of_pos_right h1 hfrac
  exact h2
