import Mathlib.Tactic

/-!
# Experiment 040: Awareness & Depth of Anesthesia

Formal verification of anesthesia depth monitoring indices and awareness risk.

## Clinical Context
- BIS (Bispectral Index): 0-100, target 40-60 for general anesthesia
- Awareness under anesthesia: catastrophic complication (~0.1-0.2%)
- Suppression Ratio (SR): % of isoelectric EEG epochs (deep anesthesia)
- Patient State Index (PSI), Entropy (SE/RE): alternative monitors
- Risk factors: TIVA without monitoring, light anesthesia, muscle relaxants
- The "triple low" hypothesis: low MAP + low BIS + low MAC → mortality risk
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- BIS-like depth index: maps effect-site concentration to 0-100 scale -/
noncomputable def depthIndex (Ce EC50 γ : ℝ) : ℝ :=
  100 * (1 - Ce ^ γ / (Ce ^ γ + EC50 ^ γ))

/-- Suppression ratio: fraction of burst-suppression (0 at light, increases with depth) -/
noncomputable def suppressionRatio (Ce threshold k : ℝ) : ℝ :=
  if Ce ≤ threshold then 0
  else k * (Ce - threshold)

/-- Awareness probability: simplified model — exponential decrease with depth -/
noncomputable def awarenessProbability (BIS : ℝ) (k₀ β : ℝ) : ℝ :=
  k₀ * BIS ^ β

/-- Triple low score: composite risk from low MAP, low BIS, low MAC -/
noncomputable def tripleLowScore (MAP BIS MAC : ℝ)
    (MAP_thresh BIS_thresh MAC_thresh : ℝ) : ℝ :=
  max 0 (MAP_thresh - MAP) + max 0 (BIS_thresh - BIS) + max 0 (MAC_thresh - MAC)

-- ============================================================
-- Theorem 1: Higher Ce → lower BIS (deeper anesthesia)
-- ============================================================

theorem higher_Ce_lower_depth (Ce₁ Ce₂ EC50 γ : ℝ)
    (hCe1 : Ce₁ > 0) (hCe2 : Ce₂ > 0) (hEC50 : EC50 > 0) (hγ : γ > 0)
    (h : Ce₁ < Ce₂)
    (hCeγ1 : Ce₁ ^ γ > 0) (hCeγ2 : Ce₂ ^ γ > 0) (hEC50γ : EC50 ^ γ > 0)
    (hmono : Ce₁ ^ γ < Ce₂ ^ γ) :
    depthIndex Ce₂ EC50 γ < depthIndex Ce₁ EC50 γ := by
  unfold depthIndex
  have hd1 : Ce₁ ^ γ + EC50 ^ γ > 0 := by linarith
  have hd2 : Ce₂ ^ γ + EC50 ^ γ > 0 := by linarith
  have hfrac : Ce₁ ^ γ / (Ce₁ ^ γ + EC50 ^ γ) < Ce₂ ^ γ / (Ce₂ ^ γ + EC50 ^ γ) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  linarith

-- ============================================================
-- Theorem 2: Zero concentration → BIS = 100 (awake)
-- ============================================================

theorem zero_Ce_awake (EC50 γ : ℝ) (hγ : γ > 0) (hEC50γ : EC50 ^ γ > 0) :
    depthIndex 0 EC50 γ = 100 := by
  unfold depthIndex
  simp [Real.zero_rpow (ne_of_gt hγ)]

-- ============================================================
-- Theorem 3: BIS is always ≤ 100
-- ============================================================

theorem depth_le_100 (Ce EC50 γ : ℝ)
    (hCeγ : Ce ^ γ ≥ 0) (hEC50γ : EC50 ^ γ > 0) :
    depthIndex Ce EC50 γ ≤ 100 := by
  unfold depthIndex
  have hd : Ce ^ γ + EC50 ^ γ > 0 := by linarith
  have hfrac : Ce ^ γ / (Ce ^ γ + EC50 ^ γ) ≥ 0 := div_nonneg (by linarith) (le_of_lt hd)
  nlinarith

-- ============================================================
-- Theorem 4: BIS is always ≥ 0 (if Ce^γ ≤ Ce^γ + EC50^γ)
-- ============================================================

theorem depth_ge_0 (Ce EC50 γ : ℝ)
    (hCeγ : Ce ^ γ ≥ 0) (hEC50γ : EC50 ^ γ > 0) :
    depthIndex Ce EC50 γ ≥ 0 := by
  unfold depthIndex
  have hd : Ce ^ γ + EC50 ^ γ > 0 := by linarith
  have hfrac : Ce ^ γ / (Ce ^ γ + EC50 ^ γ) ≤ 1 := by
    rw [div_le_one hd]; linarith
  nlinarith

-- ============================================================
-- Theorem 5: No suppression below threshold
-- ============================================================

theorem no_suppression_below_threshold (Ce threshold k : ℝ) (h : Ce ≤ threshold) :
    suppressionRatio Ce threshold k = 0 := by
  unfold suppressionRatio; simp [h]

-- ============================================================
-- Theorem 6: Triple low score ≥ 0
-- ============================================================

theorem triple_low_nonneg (MAP BIS MAC MT BT MCT : ℝ) :
    tripleLowScore MAP BIS MAC MT BT MCT ≥ 0 := by
  unfold tripleLowScore
  linarith [le_max_left 0 (MT - MAP), le_max_left 0 (BT - BIS), le_max_left 0 (MCT - MAC)]

-- ============================================================
-- Theorem 7: All above threshold → triple low score = 0
-- ============================================================

theorem all_above_threshold_no_risk (MAP BIS MAC MT BT MCT : ℝ)
    (hM : MAP ≥ MT) (hB : BIS ≥ BT) (hC : MAC ≥ MCT) :
    tripleLowScore MAP BIS MAC MT BT MCT = 0 := by
  unfold tripleLowScore
  simp [max_eq_left (by linarith : (0:ℝ) ≥ MT - MAP),
        max_eq_left (by linarith : (0:ℝ) ≥ BT - BIS),
        max_eq_left (by linarith : (0:ℝ) ≥ MCT - MAC)]

-- ============================================================
-- Theorem 8: Lower MAP increases triple low score
-- ============================================================

theorem lower_MAP_higher_risk (MAP₁ MAP₂ BIS MAC MT BT MCT : ℝ)
    (h : MAP₁ < MAP₂) :
    tripleLowScore MAP₁ BIS MAC MT BT MCT ≥ tripleLowScore MAP₂ BIS MAC MT BT MCT := by
  unfold tripleLowScore
  have : max 0 (MT - MAP₁) ≥ max 0 (MT - MAP₂) := by
    apply max_le_max_left; linarith
  linarith

-- ============================================================
-- Theorem 9: Awareness probability increases with BIS
-- ============================================================

theorem higher_BIS_more_awareness (BIS₁ BIS₂ k₀ β : ℝ)
    (hk : k₀ > 0) (hβ : β > 0)
    (hB1 : BIS₁ ≥ 0) (hB2 : BIS₂ ≥ 0)
    (h : BIS₁ < BIS₂) (hmono : BIS₁ ^ β < BIS₂ ^ β) :
    awarenessProbability BIS₁ k₀ β < awarenessProbability BIS₂ k₀ β := by
  unfold awarenessProbability
  exact mul_lt_mul_of_pos_left hmono hk

-- ============================================================
-- Theorem 10: Zero BIS → zero awareness probability
-- ============================================================

theorem zero_BIS_no_awareness (k₀ β : ℝ) (hβ : β > 0) :
    awarenessProbability 0 k₀ β = 0 := by
  unfold awarenessProbability
  simp [Real.zero_rpow (ne_of_gt hβ)]
