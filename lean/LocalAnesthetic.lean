import Mathlib.Tactic

/-!
# Experiment 042: Local Anesthetic Pharmacology

Formal verification of local anesthetic nerve blockade and toxicity thresholds.

## Clinical Context
- Local anesthetics (LA) block Na⁺ channels → nerve conduction failure
- Minimum blocking concentration (Cm): minimum Ce for complete block
- Differential blockade: small fibers (pain C-fibers) blocked before large (motor Aα)
- Maximum recommended dose (mg/kg) varies by drug
- Toxicity: CNS (seizures) before cardiac (arrhythmia)
- Lipid emulsion rescue for LA systemic toxicity (LAST)
- pKa determines onset speed (more un-ionized → faster onset)
-/

/- NOTE (all Hill equation experiments): γ is modeled as ℕ for proof convenience.
   Clinical γ values are often non-integer (e.g., BIS γ=1.47, NMB γ=3-4).
   Qualitative properties (monotonicity, boundedness, synergy) are preserved.
   Quantitative sigmoid shape may differ slightly. See Exp 008 caveat. -/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Fraction of Na channels blocked (Hill equation) -/
noncomputable def naChannelBlock (Ce Cm γ : ℝ) : ℝ :=
  Ce ^ γ / (Ce ^ γ + Cm ^ γ)

/-- Total dose from concentration and volume -/
noncomputable def totalDose (conc volume : ℝ) : ℝ :=
  conc * volume

/-- Weight-based maximum dose -/
noncomputable def maxDose (dosePerKg weight : ℝ) : ℝ :=
  dosePerKg * weight

/-- Onset speed: proportional to un-ionized fraction -/
noncomputable def onsetSpeed (fu kOn : ℝ) : ℝ :=
  kOn * fu

/-- Toxicity margin: how far below toxic threshold -/
noncomputable def toxicityMargin (maxSafe actualDose : ℝ) : ℝ :=
  maxSafe - actualDose

-- ============================================================
-- Theorem 1: Block fraction is between 0 and 1
-- ============================================================

theorem block_nonneg (Ce Cm γ : ℝ) (hCeγ : Ce ^ γ ≥ 0) (hCmγ : Cm ^ γ > 0) :
    naChannelBlock Ce Cm γ ≥ 0 := by
  unfold naChannelBlock
  exact div_nonneg (by linarith) (by linarith)

theorem block_le_one (Ce Cm γ : ℝ) (hCeγ : Ce ^ γ ≥ 0) (hCmγ : Cm ^ γ > 0) :
    naChannelBlock Ce Cm γ ≤ 1 := by
  unfold naChannelBlock
  rw [div_le_one (by linarith)]
  linarith

-- ============================================================
-- Theorem 2: Higher concentration → more block
-- ============================================================

theorem more_Ce_more_block (Ce₁ Ce₂ Cm γ : ℝ)
    (hCe1γ : Ce₁ ^ γ > 0) (hCe2γ : Ce₂ ^ γ > 0) (hCmγ : Cm ^ γ > 0)
    (hmono : Ce₁ ^ γ < Ce₂ ^ γ) :
    naChannelBlock Ce₁ Cm γ < naChannelBlock Ce₂ Cm γ := by
  unfold naChannelBlock
  have hd1 : Ce₁ ^ γ + Cm ^ γ > 0 := by linarith
  have hd2 : Ce₂ ^ γ + Cm ^ γ > 0 := by linarith
  have key : Ce₁ ^ γ * (Ce₂ ^ γ + Cm ^ γ) < Ce₂ ^ γ * (Ce₁ ^ γ + Cm ^ γ) := by
    nlinarith [mul_lt_mul_of_pos_right hmono hCmγ]
  rwa [div_lt_div_iff₀ hd1 hd2]

-- ============================================================
-- Theorem 3: At Ce = Cm, block = 50% (definition of Cm)
-- ============================================================

theorem block_half_at_Cm (Cm γ : ℝ) (hCmγ : Cm ^ γ > 0) :
    naChannelBlock Cm Cm γ = 1 / 2 := by
  unfold naChannelBlock
  have hne : Cm ^ γ + Cm ^ γ ≠ 0 := by linarith
  field_simp
  ring

-- ============================================================
-- Theorem 4: Dose is linear in volume
-- ============================================================

theorem dose_linear_volume (conc v₁ v₂ : ℝ) :
    totalDose conc (v₁ + v₂) = totalDose conc v₁ + totalDose conc v₂ := by
  unfold totalDose; ring

-- ============================================================
-- Theorem 5: Heavier patient → higher max dose
-- ============================================================

theorem heavier_higher_max (dpk w₁ w₂ : ℝ) (hd : dpk > 0) (h : w₁ < w₂) :
    maxDose dpk w₁ < maxDose dpk w₂ := by
  unfold maxDose
  exact mul_lt_mul_of_pos_left h hd

-- ============================================================
-- Theorem 6: Positive toxicity margin → safe
-- ============================================================

theorem positive_margin_safe (maxSafe actual : ℝ) (h : toxicityMargin maxSafe actual > 0) :
    actual < maxSafe := by
  unfold toxicityMargin at h; linarith

-- ============================================================
-- Theorem 7: More un-ionized → faster onset
-- ============================================================

theorem more_unionized_faster_onset (kOn fu₁ fu₂ : ℝ)
    (hk : kOn > 0) (h : fu₁ < fu₂) :
    onsetSpeed fu₁ kOn < onsetSpeed fu₂ kOn := by
  unfold onsetSpeed
  exact mul_lt_mul_of_pos_left h hk

-- ============================================================
-- Theorem 8: Zero concentration → zero block
-- ============================================================

theorem zero_Ce_no_block (Cm γ : ℝ) (hγ : γ > 0) (hCmγ : Cm ^ γ > 0) :
    naChannelBlock 0 Cm γ = 0 := by
  unfold naChannelBlock
  simp [Real.zero_rpow (ne_of_gt hγ)]

-- ============================================================
-- Theorem 9: Higher concentration → smaller margin (more dangerous)
-- ============================================================

theorem higher_dose_smaller_margin (maxS d₁ d₂ : ℝ) (h : d₁ < d₂) :
    toxicityMargin maxS d₂ < toxicityMargin maxS d₁ := by
  unfold toxicityMargin; linarith

-- ============================================================
-- Theorem 10: Dose proportional to concentration
-- ============================================================

theorem dose_proportional (c₁ c₂ vol : ℝ) (hv : vol > 0) (h : c₁ < c₂) :
    totalDose c₁ vol < totalDose c₂ vol := by
  unfold totalDose
  exact mul_lt_mul_of_pos_right h hv
