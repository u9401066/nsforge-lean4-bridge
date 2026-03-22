import Mathlib.Tactic

/-!
# Experiment 047: Malignant Hyperthermia (MH)

Formal verification of MH crisis pathophysiology and dantrolene treatment.

## Clinical Context
- MH: pharmacogenetic crisis triggered by volatile anesthetics / succinylcholine
- RyR1 mutation → uncontrolled Ca²⁺ release from sarcoplasmic reticulum
- Hypermetabolism: O₂ consumption ↑, CO₂ production ↑, temperature ↑↑
- Dantrolene: blocks RyR1 → reduces Ca²⁺ release → terminates crisis
- Dose: 2.5 mg/kg bolus, repeat until crisis resolves (no max dose)
- Temperature rise rate correlates with severity
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Calcium release rate from SR: baseline + trigger-induced excess -/
noncomputable def caReleaseRate (baseline triggerExcess : ℝ) (triggered : Bool) : ℝ :=
  if triggered then baseline + triggerExcess else baseline

/-- Temperature rise rate: proportional to excess metabolic heat -/
noncomputable def tempRiseRate (metabolicExcess heatDissipation : ℝ) : ℝ :=
  metabolicExcess - heatDissipation

/-- Dantrolene effect: reduces Ca²⁺ release by fraction f per dose -/
noncomputable def caAfterDantrolene (caRelease reductionPerDose : ℝ) (doses : ℕ) : ℝ :=
  caRelease * reductionPerDose ^ doses

/-- Clinical grading score (CGS): severity indicator based on signs -/
noncomputable def cgsScore (tempRise co2Rise ckLevel : ℝ) : ℝ :=
  tempRise + co2Rise + ckLevel

-- ============================================================
-- Theorem 1: Trigger increases Ca²⁺ release
-- ============================================================

theorem trigger_increases_ca (baseline excess : ℝ) (he : excess > 0) :
    caReleaseRate baseline excess true > caReleaseRate baseline excess false := by
  simp [caReleaseRate]; linarith

-- ============================================================
-- Theorem 2: Without trigger, release is baseline
-- ============================================================

theorem no_trigger_baseline (baseline excess : ℝ) :
    caReleaseRate baseline excess false = baseline := by
  unfold caReleaseRate; simp

-- ============================================================
-- Theorem 3: Positive net heat → temperature rises
-- ============================================================

theorem excess_heat_causes_rise (metabolic dissipation : ℝ) (h : metabolic > dissipation) :
    tempRiseRate metabolic dissipation > 0 := by
  unfold tempRiseRate; linarith

-- ============================================================
-- Theorem 4: Dantrolene reduces Ca²⁺ (single dose)
-- ============================================================

theorem dantrolene_single_dose (ca r : ℝ) (hca : ca > 0) (hr : 0 < r) (hr1 : r < 1) :
    caAfterDantrolene ca r 1 < ca := by
  unfold caAfterDantrolene
  simp [pow_one]
  exact mul_lt_of_lt_one_right hca hr1

-- ============================================================
-- Theorem 5: Each additional dantrolene dose further reduces Ca²⁺
-- ============================================================

theorem more_dantrolene_less_ca (ca r : ℝ) (n : ℕ) (hca : ca > 0) (hr : 0 < r) (hr1 : r < 1) :
    caAfterDantrolene ca r (n + 1) < caAfterDantrolene ca r n := by
  unfold caAfterDantrolene
  have hpow : r ^ n > 0 := pow_pos hr n
  have hcr : ca * r ^ n > 0 := mul_pos hca hpow
  calc ca * r ^ (n + 1) = (ca * r ^ n) * r := by ring
    _ < ca * r ^ n := mul_lt_of_lt_one_right hcr hr1

-- ============================================================
-- Theorem 6: Ca²⁺ after treatment is always positive (never zero)
-- ============================================================

theorem ca_always_positive (ca r : ℝ) (n : ℕ) (hca : ca > 0) (hr : r > 0) :
    caAfterDantrolene ca r n > 0 := by
  unfold caAfterDantrolene
  exact mul_pos hca (pow_pos hr n)

-- ============================================================
-- Theorem 7: Zero dantrolene → unchanged
-- ============================================================

theorem zero_dantrolene_unchanged (ca r : ℝ) :
    caAfterDantrolene ca r 0 = ca := by
  unfold caAfterDantrolene; simp

-- ============================================================
-- Theorem 8: CGS increases with temperature rise
-- ============================================================

theorem higher_temp_higher_cgs (t₁ t₂ co2 ck : ℝ) (h : t₁ < t₂) :
    cgsScore t₁ co2 ck < cgsScore t₂ co2 ck := by
  unfold cgsScore; linarith

-- ============================================================
-- Theorem 9: CGS is monotone in each component
-- ============================================================

theorem cgs_monotone_co2 (temp c₁ c₂ ck : ℝ) (h : c₁ < c₂) :
    cgsScore temp c₁ ck < cgsScore temp c₂ ck := by
  unfold cgsScore; linarith

-- ============================================================
-- Theorem 10: Cooling reduces net heat production
-- ============================================================

theorem cooling_helps (metabolic d₁ d₂ : ℝ) (h : d₁ < d₂) :
    tempRiseRate metabolic d₂ < tempRiseRate metabolic d₁ := by
  unfold tempRiseRate; linarith
