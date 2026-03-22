import Mathlib.Tactic

/-!
# Experiment 041: Emergence & Recovery from Anesthesia

Formal verification of emergence pharmacokinetics and recovery criteria.

## Clinical Context
- Emergence: transition from unconscious to conscious (BIS 40→60→80)
- Recovery depends on context-sensitive half-time (CSHT)
- Decrement time: time for Ce to drop by X% after stopping infusion
- Extubation criteria: adequate ventilation, airway reflexes, consciousness
- Time to eye opening correlates with Ce dropping below awakening threshold
- Longer infusions → longer emergence (context sensitivity)
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Effect-site concentration decay after stopping infusion (mono-exponential approx) -/
noncomputable def ceDecay (Ce₀ ke t : ℝ) : ℝ :=
  Ce₀ * Real.exp (-ke * t)

/-- Time to reach target concentration (inverse of decay) -/
noncomputable def timeToTarget (Ce₀ Ctarget ke : ℝ) : ℝ :=
  Real.log (Ce₀ / Ctarget) / ke

/-- Recovery index: composite score based on multiple criteria -/
noncomputable def recoveryScore (BIS tidal_vol reflexGrade : ℝ) : ℝ :=
  BIS + tidal_vol + reflexGrade

/-- Fractional decrement: Ce(t)/Ce₀ -/
noncomputable def fractionalRemaining (ke t : ℝ) : ℝ :=
  Real.exp (-ke * t)

-- ============================================================
-- Theorem 1: Ce decays monotonically over time
-- ============================================================

theorem ce_decay_monotone (Ce₀ ke t₁ t₂ : ℝ)
    (hCe : Ce₀ > 0) (hke : ke > 0) (ht : t₁ < t₂) :
    ceDecay Ce₀ ke t₂ < ceDecay Ce₀ ke t₁ := by
  unfold ceDecay
  apply mul_lt_mul_of_pos_left _ hCe
  exact Real.exp_lt_exp.mpr (by nlinarith)

-- ============================================================
-- Theorem 2: Ce at time 0 = initial concentration
-- ============================================================

theorem ce_at_zero (Ce₀ ke : ℝ) :
    ceDecay Ce₀ ke 0 = Ce₀ := by
  unfold ceDecay
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 3: Ce is always positive (if Ce₀ > 0)
-- ============================================================

theorem ce_always_pos (Ce₀ ke t : ℝ) (hCe : Ce₀ > 0) :
    ceDecay Ce₀ ke t > 0 := by
  unfold ceDecay
  exact mul_pos hCe (Real.exp_pos _)

-- ============================================================
-- Theorem 4: Fractional remaining is always in (0, 1] for t ≥ 0, ke > 0
-- ============================================================

theorem fractional_pos (ke t : ℝ) :
    fractionalRemaining ke t > 0 := by
  unfold fractionalRemaining
  exact Real.exp_pos _

theorem fractional_le_one (ke t : ℝ) (hke : ke > 0) (ht : t ≥ 0) :
    fractionalRemaining ke t ≤ 1 := by
  unfold fractionalRemaining
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith)

-- ============================================================
-- Theorem 5: Higher ke → faster decay (faster emergence)
-- ============================================================

theorem faster_ke_faster_decay (Ce₀ ke₁ ke₂ t : ℝ)
    (hCe : Ce₀ > 0) (ht : t > 0) (hke : ke₁ < ke₂) :
    ceDecay Ce₀ ke₂ t < ceDecay Ce₀ ke₁ t := by
  unfold ceDecay
  apply mul_lt_mul_of_pos_left _ hCe
  exact Real.exp_lt_exp.mpr (by nlinarith)

-- ============================================================
-- Theorem 6: Higher initial Ce → longer time to target
-- ============================================================

theorem higher_Ce_longer_emergence (Ce₁ Ce₂ Ct ke : ℝ)
    (hCe1 : Ce₁ > 0) (hCe2 : Ce₂ > 0) (hCt : Ct > 0)
    (hke : ke > 0) (h : Ce₁ < Ce₂)
    (h1 : Ce₁ > Ct) (h2 : Ce₂ > Ct) :
    timeToTarget Ce₁ Ct ke < timeToTarget Ce₂ Ct ke := by
  unfold timeToTarget
  apply div_lt_div_of_pos_right _ hke
  apply Real.log_lt_log
  · exact div_pos hCe1 hCt
  · exact div_lt_div_of_pos_right h hCt

-- ============================================================
-- Theorem 7: Recovery score improves with higher BIS
-- ============================================================

theorem higher_BIS_better_recovery (BIS₁ BIS₂ tv rg : ℝ) (h : BIS₁ < BIS₂) :
    recoveryScore BIS₁ tv rg < recoveryScore BIS₂ tv rg := by
  unfold recoveryScore; linarith

-- ============================================================
-- Theorem 8: Decay compounds over sequential intervals
-- ============================================================

theorem decay_compounds (Ce₀ ke t₁ t₂ : ℝ) :
    ceDecay Ce₀ ke (t₁ + t₂) = ceDecay (ceDecay Ce₀ ke t₁) ke t₂ := by
  unfold ceDecay
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

-- ============================================================
-- Theorem 9: Faster elimination → shorter time to target
-- ============================================================

-- Faster elimination → shorter time to target
theorem faster_elim_shorter_time (Ce₀ Ct ke₁ ke₂ : ℝ)
    (hCe : Ce₀ > 0) (hCt : Ct > 0) (hCeCt : Ce₀ > Ct)
    (hke1 : ke₁ > 0) (hke2 : ke₂ > 0) (h : ke₁ < ke₂) :
    timeToTarget Ce₀ Ct ke₂ < timeToTarget Ce₀ Ct ke₁ := by
  unfold timeToTarget
  have hlog : Real.log (Ce₀ / Ct) > 0 := by
    apply Real.log_pos
    exact (one_lt_div hCt).mpr hCeCt
  exact div_lt_div_of_pos_left hlog hke1 h
