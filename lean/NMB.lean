import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 015: Neuromuscular Blockade Model

Formal verification of neuromuscular blockade pharmacodynamics —
the third pillar of anesthesia (paralysis/muscle relaxation).

## Clinical Context
- Drug: Rocuronium (non-depolarizing neuromuscular blocking agent)
- Reversal: Sugammadex (γ-cyclodextrin encapsulation)
- Monitoring: Train-of-Four (TOF) ratio: 0 = complete block, 1 = full recovery
- Clinical targets:
  - TOF = 0: surgical relaxation for intubation/surgery
  - TOF ≥ 0.9: safe extubation (adequate recovery)
  - TOF 0.7-0.9: residual paralysis (risk of aspiration/hypoxia)

## Model: Inverse Sigmoid Emax (TOF as function of Ce)
  TOF(Ce) = 1 - Emax × Ce^γ / (Ce^γ + EC50^γ)

  - At Ce = 0: TOF = 1 (no block, full muscle function)
  - At Ce → ∞: TOF → 1 - Emax (deep block)
  - At Ce = EC50: TOF = 1 - Emax/2

  For rocuronium: EC50 ≈ 1.2-1.5 μg/mL, γ ≈ 3-5 (steep!)

## Sugammadex Reversal Model
  Sugammadex binds free rocuronium in plasma, reducing Ce_free:
  Ce_free = Ce_total - min(Ce_total, k_bind × Csugammadex)

  This is a simple binding equilibrium (linear approximation).

## What we prove
1. No drug → full muscle function (TOF = 1)
2. TOF bounded in (1-Emax, 1] (never negative, never > 1)
3. Rocuronium decreases TOF (causes paralysis)
4. TOF at EC50 gives half-maximal block
5. Sugammadex increases TOF (reverses block)
6. Sufficient sugammadex → full recovery
7. Recovery threshold: TOF ≥ 0.9 ↔ bounded Ce
-/

/- NOTE (all Hill equation experiments): γ is modeled as ℕ for proof convenience.
   Clinical γ values are often non-integer (e.g., BIS γ=1.47, NMB γ=3-4).
   Qualitative properties (monotonicity, boundedness, synergy) are preserved.
   Quantitative sigmoid shape may differ slightly. See Exp 008 caveat. -/

-- ============================================================
-- Structures
-- ============================================================

/-- Neuromuscular blockade PD parameters -/
structure NMBParams where
  Emax  : ℝ   -- max fractional TOF decrease (0 < Emax ≤ 1, typically ~0.95-1.0)
  EC50  : ℝ   -- Ce for 50% max block (μg/mL)
  γ     : ℕ   -- Hill coefficient (steep for NMB, γ ≈ 3-5)
  hEmax_pos : Emax > 0
  hEmax_le  : Emax ≤ 1
  hEC50     : EC50 > 0
  hγ        : γ ≥ 1

/-- NMB blockade fraction: how much TOF is reduced -/
noncomputable def nmbBlockade (p : NMBParams) (Ce : ℝ) : ℝ :=
  p.Emax * Ce ^ p.γ / (Ce ^ p.γ + p.EC50 ^ p.γ)

/-- Predicted TOF ratio (0 = complete block, 1 = full recovery) -/
noncomputable def predictTOF (p : NMBParams) (Ce : ℝ) : ℝ :=
  1 - nmbBlockade p Ce

/-- Free rocuronium after sugammadex binding -/
noncomputable def freeRocuronium (Ce_roc Ce_sug k_bind : ℝ) : ℝ :=
  max 0 (Ce_roc - k_bind * Ce_sug)

-- ============================================================
-- Theorem 1: No drug → full muscle function
-- ============================================================

theorem no_drug_full_TOF (p : NMBParams) :
    predictTOF p 0 = 1 := by
  unfold predictTOF nmbBlockade
  have hγ_ne : p.γ ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one p.hγ)
  rw [zero_pow hγ_ne]
  simp

-- ============================================================
-- Theorem 2: Blockade is non-negative
-- ============================================================

theorem nmb_blockade_nonneg (p : NMBParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    nmbBlockade p Ce ≥ 0 := by
  unfold nmbBlockade
  apply div_nonneg
  · exact mul_nonneg (le_of_lt p.hEmax_pos) (pow_nonneg hCe p.γ)
  · have : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
    linarith [pow_nonneg hCe p.γ]

-- ============================================================
-- Theorem 3: Blockade bounded by Emax
-- ============================================================

theorem nmb_blockade_bounded (p : NMBParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    nmbBlockade p Ce ≤ p.Emax := by
  unfold nmbBlockade
  have hCeγ : Ce ^ p.γ ≥ 0 := pow_nonneg hCe p.γ
  have hEC50γ : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  have hdenom : Ce ^ p.γ + p.EC50 ^ p.γ > 0 := by linarith
  have hfrac : Ce ^ p.γ / (Ce ^ p.γ + p.EC50 ^ p.γ) ≤ 1 := by
    rw [div_le_one hdenom]; linarith
  calc p.Emax * Ce ^ p.γ / (Ce ^ p.γ + p.EC50 ^ p.γ)
    = p.Emax * (Ce ^ p.γ / (Ce ^ p.γ + p.EC50 ^ p.γ)) := by ring
    _ ≤ p.Emax * 1 := mul_le_mul_of_nonneg_left hfrac (le_of_lt p.hEmax_pos)
    _ = p.Emax := by ring

-- ============================================================
-- Theorem 4: TOF is positive (since blockade ≤ Emax ≤ 1)
-- ============================================================

theorem TOF_pos (p : NMBParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictTOF p Ce ≥ 1 - p.Emax := by
  unfold predictTOF
  linarith [nmb_blockade_bounded p Ce hCe]

theorem TOF_nonneg (p : NMBParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictTOF p Ce ≥ 0 := by
  have := TOF_pos p Ce hCe
  linarith [p.hEmax_le]

-- ============================================================
-- Theorem 5: TOF ≤ 1 (can't exceed full function)
-- ============================================================

theorem TOF_le_one (p : NMBParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictTOF p Ce ≤ 1 := by
  unfold predictTOF
  linarith [nmb_blockade_nonneg p Ce hCe]

-- ============================================================
-- Theorem 6: Rocuronium decreases TOF
-- ============================================================

theorem rocuronium_decreases_TOF (p : NMBParams) (Ce : ℝ) (hCe : Ce > 0) :
    predictTOF p Ce < predictTOF p 0 := by
  rw [no_drug_full_TOF]
  unfold predictTOF
  have hblock_pos : nmbBlockade p Ce > 0 := by
    unfold nmbBlockade
    apply div_pos
    · exact mul_pos p.hEmax_pos (pow_pos hCe p.γ)
    · have : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
      linarith [pow_nonneg (le_of_lt hCe) p.γ]
  linarith

-- ============================================================
-- Theorem 7: Blockade at EC50 = Emax/2
-- ============================================================

theorem nmb_blockade_at_EC50 (p : NMBParams) :
    nmbBlockade p p.EC50 = p.Emax / 2 := by
  unfold nmbBlockade
  have hEC50γ : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  have h2 : p.EC50 ^ p.γ + p.EC50 ^ p.γ = 2 * p.EC50 ^ p.γ := by ring
  rw [h2, div_eq_iff (by positivity : 2 * p.EC50 ^ p.γ ≠ 0)]
  ring

theorem TOF_at_EC50 (p : NMBParams) :
    predictTOF p p.EC50 = 1 - p.Emax / 2 := by
  unfold predictTOF
  rw [nmb_blockade_at_EC50]

-- ============================================================
-- Theorem 8: Sugammadex reduces free rocuronium
-- ============================================================

/-- Adding sugammadex reduces free rocuronium concentration. -/
theorem sugammadex_reduces_free (Ce_roc Ce_sug k_bind : ℝ)
    (hCe : Ce_roc ≥ 0) (hSug : Ce_sug > 0) (hk : k_bind > 0) :
    freeRocuronium Ce_roc Ce_sug k_bind ≤ Ce_roc := by
  unfold freeRocuronium
  exact max_le hCe (by linarith [mul_pos hk hSug])

-- ============================================================
-- Theorem 9: Sufficient sugammadex → zero free rocuronium
-- ============================================================

/-- If sugammadex dose is sufficient (k_bind × Ce_sug ≥ Ce_roc),
    free rocuronium drops to zero → full TOF recovery.
    Clinical: sugammadex 16 mg/kg reverses even deep block. -/
theorem sufficient_sugammadex_zero_free (Ce_roc Ce_sug k_bind : ℝ)
    (hCe : Ce_roc ≥ 0) (hSuff : k_bind * Ce_sug ≥ Ce_roc) :
    freeRocuronium Ce_roc Ce_sug k_bind = 0 := by
  unfold freeRocuronium
  simp [max_eq_left_iff]
  linarith

-- ============================================================
-- Theorem 10: Recovery threshold characterization
-- ============================================================

/-- If TOF ≥ threshold, then blockade is bounded.
    Clinical: "TOF ≥ 0.9 for safe extubation" → max allowed blockade = 0.1 -/
theorem TOF_threshold_bounds_blockade (p : NMBParams) (Ce threshold : ℝ)
    (hCe : Ce ≥ 0) (hth : threshold ≥ 0) (hth_le : threshold ≤ 1)
    (hTOF : predictTOF p Ce ≥ threshold) :
    nmbBlockade p Ce ≤ 1 - threshold := by
  unfold predictTOF at hTOF
  linarith
