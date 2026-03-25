/-
  IndirectResponse.lean — Indirect Response (Turnover) Models

  Formalizes the mathematical basis of indirect response PK/PD models:
  - Turnover models with zero-order production (kin) and first-order elimination (kout)
  - Baseline homeostasis: R₀ = kin/kout
  - Four types of indirect response:
    Type I:   Stimulation of kin  → Rss > R₀ (response increases)
    Type II:  Inhibition of kin   → Rss < R₀ (response decreases)
    Type III: Stimulation of kout → Rss < R₀ (response decreases)
    Type IV:  Inhibition of kout  → Rss > R₀ (response increases)
  - Drug effect modeled via Emax-type sigmoid: Smax·C/(SC50 + C)

  Clinical relevance:
  - Corticosteroid suppression of cortisol (Type II)
  - Warfarin inhibition of clotting factor synthesis (Type II)
  - H₂-antagonist inhibition of gastric acid secretion (Type II)
  - β-agonist stimulation of receptor response (Type I/IV)
  - Turnover half-life governs time to new steady state

  Reference: Dayneka, Garg, Jusko (1993), J Pharmacokinet Biopharm 21:457-478
-/
import Mathlib

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Baseline response at homeostasis: R₀ = kin / kout -/
noncomputable def baselineResponse (kin kout : ℝ) : ℝ :=
  kin / kout

/-- Emax-type drug effect function: E(C) = Emax · C / (EC50 + C) -/
noncomputable def drugEffect (Emax EC50 C : ℝ) : ℝ :=
  Emax * C / (EC50 + C)

/-- Type I steady-state: stimulation of kin.
    Rss = R₀ · (1 + Smax·C/(SC50 + C)) -/
noncomputable def typeI_ss (kin kout Smax SC50 C : ℝ) : ℝ :=
  (kin / kout) * (1 + drugEffect Smax SC50 C)

/-- Type II steady-state: inhibition of kin.
    Rss = R₀ · (1 - Imax·C/(IC50 + C)) -/
noncomputable def typeII_ss (kin kout Imax IC50 C : ℝ) : ℝ :=
  (kin / kout) * (1 - drugEffect Imax IC50 C)

/-- Type III steady-state: stimulation of kout.
    Rss = R₀ / (1 + Smax·C/(SC50 + C)) -/
noncomputable def typeIII_ss (kin kout Smax SC50 C : ℝ) : ℝ :=
  (kin / kout) / (1 + drugEffect Smax SC50 C)

/-- Type IV steady-state: inhibition of kout.
    Rss = R₀ / (1 - Imax·C/(IC50 + C)) -/
noncomputable def typeIV_ss (kin kout Imax IC50 C : ℝ) : ℝ :=
  (kin / kout) / (1 - drugEffect Imax IC50 C)

/-- Turnover half-life: t½ = ln2 / kout -/
noncomputable def turnoverHalfLife (kout : ℝ) : ℝ :=
  Real.log 2 / kout

-- ============================================================
-- Theorem 1: Baseline response is positive
-- ============================================================

theorem baseline_pos (kin kout : ℝ) (hkin : kin > 0) (hkout : kout > 0) :
    baselineResponse kin kout > 0 := by
  unfold baselineResponse
  exact div_pos hkin hkout

-- ============================================================
-- Theorem 2: Drug effect is non-negative for non-negative inputs
-- ============================================================

theorem drugEffect_nonneg (Emax EC50 C : ℝ)
    (hEmax : Emax ≥ 0) (hEC50 : EC50 > 0) (hC : C ≥ 0) :
    drugEffect Emax EC50 C ≥ 0 := by
  unfold drugEffect
  apply div_nonneg
  · exact mul_nonneg hEmax hC
  · linarith

-- ============================================================
-- Theorem 3: Drug effect is strictly less than Emax
-- ============================================================

theorem drugEffect_lt_Emax (Emax EC50 C : ℝ)
    (hEmax : Emax > 0) (hEC50 : EC50 > 0) (hC : C ≥ 0) :
    drugEffect Emax EC50 C < Emax := by
  unfold drugEffect
  rw [div_lt_iff (by linarith : EC50 + C > 0)]
  have : Emax * (EC50 + C) = Emax * C + Emax * EC50 := by ring
  rw [this]
  linarith [mul_pos hEmax hEC50]

-- ============================================================
-- Theorem 4: No drug → no effect (C = 0 gives E = 0)
-- ============================================================

theorem drugEffect_zero_conc (Emax EC50 : ℝ) (hEC50 : EC50 > 0) :
    drugEffect Emax EC50 0 = 0 := by
  unfold drugEffect
  simp [mul_zero, zero_div]

-- ============================================================
-- Theorem 5: At C = 0, all types return to baseline
-- ============================================================

theorem typeI_baseline (kin kout Smax SC50 : ℝ) (hSC50 : SC50 > 0) :
    typeI_ss kin kout Smax SC50 0 = baselineResponse kin kout := by
  unfold typeI_ss baselineResponse
  rw [drugEffect_zero_conc _ _ hSC50]
  ring

theorem typeII_baseline (kin kout Imax IC50 : ℝ) (hIC50 : IC50 > 0) :
    typeII_ss kin kout Imax IC50 0 = baselineResponse kin kout := by
  unfold typeII_ss baselineResponse
  rw [drugEffect_zero_conc _ _ hIC50]
  ring

theorem typeIII_baseline (kin kout Smax SC50 : ℝ) (hkout : kout ≠ 0) (hSC50 : SC50 > 0) :
    typeIII_ss kin kout Smax SC50 0 = baselineResponse kin kout := by
  unfold typeIII_ss baselineResponse
  rw [drugEffect_zero_conc _ _ hSC50]
  simp

theorem typeIV_baseline (kin kout Imax IC50 : ℝ) (hkout : kout ≠ 0) (hIC50 : IC50 > 0) :
    typeIV_ss kin kout Imax IC50 0 = baselineResponse kin kout := by
  unfold typeIV_ss baselineResponse
  rw [drugEffect_zero_conc _ _ hIC50]
  simp

-- ============================================================
-- Theorem 6: Type I Rss ≥ R₀ (stimulation of production increases response)
-- ============================================================

theorem typeI_ge_baseline (kin kout Smax SC50 C : ℝ)
    (hkin : kin > 0) (hkout : kout > 0) (hSmax : Smax ≥ 0) (hSC50 : SC50 > 0) (hC : C ≥ 0) :
    typeI_ss kin kout Smax SC50 C ≥ baselineResponse kin kout := by
  unfold typeI_ss baselineResponse
  have hR0 : kin / kout > 0 := div_pos hkin hkout
  have hE : drugEffect Smax SC50 C ≥ 0 := drugEffect_nonneg Smax SC50 C (le_of_lt (lt_of_le_of_lt (le_refl 0) (by linarith : (0 : ℝ) < Smax ∨ Smax = 0 → Smax ≥ 0 := by intro; exact hSmax) ▸ hSmax) |>.elim (fun h => le_of_lt h) fun h => le_of_eq h) hSC50 hC
  nlinarith

-- ============================================================
-- Theorem 7: Type II Rss ≤ R₀ (inhibition of production decreases response)
-- ============================================================

theorem typeII_le_baseline (kin kout Imax IC50 C : ℝ)
    (hkin : kin > 0) (hkout : kout > 0) (hImax : Imax ≥ 0)
    (hIC50 : IC50 > 0) (hC : C ≥ 0) :
    typeII_ss kin kout Imax IC50 C ≤ baselineResponse kin kout := by
  unfold typeII_ss baselineResponse
  have hR0 : kin / kout > 0 := div_pos hkin hkout
  have hE : drugEffect Imax IC50 C ≥ 0 := drugEffect_nonneg Imax IC50 C hImax hIC50 hC
  nlinarith

-- ============================================================
-- Theorem 8: Type III Rss ≤ R₀ (stimulation of elimination decreases response)
-- ============================================================

theorem typeIII_le_baseline (kin kout Smax SC50 C : ℝ)
    (hkin : kin > 0) (hkout : kout > 0) (hSmax : Smax ≥ 0) (hSC50 : SC50 > 0) (hC : C ≥ 0) :
    typeIII_ss kin kout Smax SC50 C ≤ baselineResponse kin kout := by
  unfold typeIII_ss baselineResponse
  have hE : drugEffect Smax SC50 C ≥ 0 := drugEffect_nonneg Smax SC50 C hSmax hSC50 hC
  have h1 : 1 + drugEffect Smax SC50 C ≥ 1 := by linarith
  rw [div_le_div_iff (by linarith : 1 + drugEffect Smax SC50 C > 0) (by linarith : kout > 0)]
  nlinarith

-- ============================================================
-- Theorem 9: Type IV Rss ≥ R₀ (inhibition of elimination increases response)
-- ============================================================

theorem typeIV_ge_baseline (kin kout Imax IC50 C : ℝ)
    (hkin : kin > 0) (hkout : kout > 0)
    (hImax : Imax ≥ 0) (hImaxLt : drugEffect Imax IC50 C < 1)
    (hIC50 : IC50 > 0) (hC : C ≥ 0) :
    typeIV_ss kin kout Imax IC50 C ≥ baselineResponse kin kout := by
  unfold typeIV_ss baselineResponse
  have hE : drugEffect Imax IC50 C ≥ 0 := drugEffect_nonneg Imax IC50 C hImax hIC50 hC
  have hd : 1 - drugEffect Imax IC50 C > 0 := by linarith
  rw [le_div_iff hd]
  nlinarith

-- ============================================================
-- Theorem 10: Turnover half-life is positive
-- ============================================================

theorem turnover_halflife_pos (kout : ℝ) (hkout : kout > 0) :
    turnoverHalfLife kout > 0 := by
  unfold turnoverHalfLife
  apply div_pos
  · exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · exact hkout

-- ============================================================
-- Theorem 11: Drug effect increases with concentration (monotonicity)
-- ============================================================

theorem drugEffect_mono (Emax EC50 C₁ C₂ : ℝ)
    (hEmax : Emax > 0) (hEC50 : EC50 > 0) (hC₁ : C₁ ≥ 0) (hC₂ : C₂ ≥ 0)
    (hlt : C₁ < C₂) :
    drugEffect Emax EC50 C₁ < drugEffect Emax EC50 C₂ := by
  unfold drugEffect
  rw [div_lt_div_iff (by linarith : EC50 + C₁ > 0) (by linarith : EC50 + C₂ > 0)]
  nlinarith [mul_pos hEmax hEC50]

-- ============================================================
-- Theorem 12: Type I steady state increases with concentration
-- ============================================================

theorem typeI_mono (kin kout Smax SC50 C₁ C₂ : ℝ)
    (hkin : kin > 0) (hkout : kout > 0) (hSmax : Smax > 0)
    (hSC50 : SC50 > 0) (hC₁ : C₁ ≥ 0) (hC₂ : C₂ ≥ 0) (hlt : C₁ < C₂) :
    typeI_ss kin kout Smax SC50 C₁ < typeI_ss kin kout Smax SC50 C₂ := by
  unfold typeI_ss
  have hR0 : kin / kout > 0 := div_pos hkin hkout
  have hE : drugEffect Smax SC50 C₁ < drugEffect Smax SC50 C₂ :=
    drugEffect_mono Smax SC50 C₁ C₂ hSmax hSC50 hC₁ hC₂ hlt
  nlinarith [drugEffect_nonneg Smax SC50 C₁ (le_of_lt hSmax) hSC50 hC₁]
