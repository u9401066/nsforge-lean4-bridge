import Mathlib.Tactic

/-!
# Experiment 047: Malignant Hyperthermia (MH)

Formal verification of MH crisis pathophysiology and dantrolene treatment.

## Clinical Context
- MH: pharmacogenetic crisis triggered by volatile anesthetics / succinylcholine
- RyR1 mutation → uncontrolled Ca²⁺ release from sarcoplasmic reticulum
- Hypermetabolism: O₂ consumption ↑, CO₂ production ↑, temperature ↑↑
- Dantrolene: directly blocks RyR1 → reduces Ca²⁺ release → terminates crisis
- Dose: 2.5 mg/kg bolus, repeat until crisis resolves (no max dose)
- Temperature rise rate correlates with severity

## ⚠️ Clinical Review (2026-03-22, project team review)
### Corrections from previous version:
1. Dantrolene model: Changed from exponential decay to threshold-based
   RyR1 blocking model. Dantrolene binds RyR1 channels in a dose-response
   manner; at sufficient concentration, Ca²⁺ release returns to baseline.
   The key property is that a THRESHOLD dose exists, not geometric decay.
2. CGS: Changed from continuous additive to categorical scoring system.
   The real Clinical Grading Scale (Larach et al.) uses weighted categorical
   grades, not continuous variable addition. We now model it as a
   categorical enum with ordering rather than a sum.
3. Added baseline Ca²⁺ concept — dantrolene goal is return to baseline,
   not reduction to zero.

## References
- Rosenberg H et al. Orphanet J Rare Dis 2015;10:93.
- Larach MG et al. Anesthesiology 1994;80:771-779. (CGS)
- Paul-Pletzer K et al. Biochem J 2002;367:423-431. (Dantrolene-RyR1 binding)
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

/-- Dantrolene effect on Ca²⁺ release: dose-response with threshold.
    At dantrolene concentration ≥ threshold, Ca²⁺ returns near baseline.
    Model: effective_release = baseline + excess × max(0, 1 - dant/threshold)
    This captures:
    - Sub-threshold: partial reduction proportional to dose
    - At/above threshold: excess Ca²⁺ release eliminated
    - Baseline Ca²⁺ is preserved (physiologically necessary) -/
noncomputable def caWithDantrolene (baseline excess dantConc threshold : ℝ) : ℝ :=
  baseline + excess * max 0 (1 - dantConc / threshold)

/-- CGS severity levels (categorical, not continuous) -/
inductive CGSRank : Type where
  | unlikely    : CGSRank  -- MH rank 1
  | somewhat    : CGSRank  -- MH rank 2-3
  | veryLikely  : CGSRank  -- MH rank 4-5
  | almostCertain : CGSRank  -- MH rank 6
  deriving DecidableEq

/-- CGS rank ordering (more severe = higher) -/
def cgsRankOrd : CGSRank → ℕ
  | CGSRank.unlikely => 0
  | CGSRank.somewhat => 1
  | CGSRank.veryLikely => 2
  | CGSRank.almostCertain => 3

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
-- Theorem 4: Dantrolene at threshold → returns to baseline
-- Key clinical property: sufficient dantrolene eliminates crisis
-- ============================================================

theorem dantrolene_at_threshold (baseline excess threshold : ℝ)
    (ht : threshold > 0) :
    caWithDantrolene baseline excess threshold threshold = baseline := by
  unfold caWithDantrolene
  simp [div_self (ne_of_gt ht)]

-- ============================================================
-- Theorem 5: Above threshold → still baseline (no overcorrection)
-- Dantrolene has no paradoxical effect on baseline Ca²⁺
-- ============================================================

theorem dantrolene_above_threshold (baseline excess dant threshold : ℝ)
    (ht : threshold > 0) (hd : dant ≥ threshold) (_hexcess : excess ≥ 0) :
    caWithDantrolene baseline excess dant threshold = baseline := by
  unfold caWithDantrolene
  have h1 : dant / threshold ≥ 1 := le_div_iff₀ ht |>.mpr (by linarith)
  have h2 : 1 - dant / threshold ≤ 0 := by linarith
  simp [max_eq_left h2, mul_zero, add_zero]

-- ============================================================
-- Theorem 6: Zero dantrolene → full crisis Ca²⁺
-- ============================================================

theorem no_dantrolene_full_crisis (baseline excess threshold : ℝ)
    (_ht : threshold > 0) (_hexcess : excess > 0) :
    caWithDantrolene baseline excess 0 threshold = baseline + excess := by
  unfold caWithDantrolene
  simp

-- ============================================================
-- Theorem 7: Dantrolene always preserves baseline Ca²⁺
-- Biologically essential: cells need baseline Ca²⁺ to function
-- ============================================================

theorem baseline_preserved (baseline excess dant threshold : ℝ)
    (_hb : baseline > 0) (hexcess : excess ≥ 0) (_ht : threshold > 0) :
    caWithDantrolene baseline excess dant threshold ≥ baseline := by
  unfold caWithDantrolene
  linarith [mul_nonneg hexcess (le_max_left (0 : ℝ) (1 - dant / threshold))]

-- ============================================================
-- Theorem 8: More dantrolene → less Ca²⁺ (monotone decrease)
-- ============================================================

theorem more_dantrolene_less_ca (baseline excess d₁ d₂ threshold : ℝ)
    (ht : threshold > 0) (hexcess : excess > 0)
    (hd : d₁ < d₂) (hd₁_sub : d₁ < threshold) (hd₂_sub : d₂ ≤ threshold) :
    caWithDantrolene baseline excess d₂ threshold <
    caWithDantrolene baseline excess d₁ threshold := by
  unfold caWithDantrolene
  have ht_ne : threshold ≠ 0 := ne_of_gt ht
  have h1 : (0 : ℝ) < 1 - d₁ / threshold := by
    have : d₁ / threshold < 1 := (div_lt_one ht).mpr (by linarith)
    linarith
  have h2 : (0 : ℝ) ≤ 1 - d₂ / threshold := by
    have : d₂ / threshold ≤ 1 := (div_le_one ht).mpr (by linarith)
    linarith
  have hmax1 : max (0 : ℝ) (1 - d₁ / threshold) = 1 - d₁ / threshold :=
    max_eq_right (le_of_lt h1)
  have hmax2 : max (0 : ℝ) (1 - d₂ / threshold) = 1 - d₂ / threshold :=
    max_eq_right h2
  simp only [hmax1, hmax2]
  have : d₁ / threshold < d₂ / threshold := div_lt_div_of_pos_right hd ht
  nlinarith

-- ============================================================
-- Theorem 9: CGS rank ordering is well-defined (monotone)
-- ============================================================

theorem cgs_rank_monotone :
    cgsRankOrd CGSRank.unlikely < cgsRankOrd CGSRank.somewhat ∧
    cgsRankOrd CGSRank.somewhat < cgsRankOrd CGSRank.veryLikely ∧
    cgsRankOrd CGSRank.veryLikely < cgsRankOrd CGSRank.almostCertain := by
  simp [cgsRankOrd]

-- ============================================================
-- Theorem 10: Cooling reduces net heat production
-- ============================================================

theorem cooling_helps (metabolic d₁ d₂ : ℝ) (h : d₁ < d₂) :
    tempRiseRate metabolic d₂ < tempRiseRate metabolic d₁ := by
  unfold tempRiseRate; linarith
