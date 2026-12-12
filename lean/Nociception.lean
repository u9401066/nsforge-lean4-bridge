import Mathlib.Tactic

/-!
# Experiment 034: Pain & Nociception Model

Formal verification of nociceptive balance during anesthesia.

## Clinical Context
- Nociception-Antinociception (NAN) balance determines hemodynamic response to pain
- Surgical stimulation generates nociceptive input (N)
- Opioids provide antinociception (A)
- Response = N - A: positive → sympathetic activation (↑HR, ↑BP)
- Nociceptive response index: NRI = sigmoid(N - A)
- Clinical goal: keep NRI in a safe zone (not too high = pain, not too low = overdose)
- Analgesia Nociception Index (ANI), Surgical Pleth Index (SPI) monitor this

## Model
  NRI = Emax × (N-A)^γ / ((N-A)^γ + C50^γ) when N > A
  NRI = 0 when N ≤ A
-/

/- NOTE (all Hill equation experiments): γ is modeled as ℕ for proof convenience.
   Clinical γ values are often non-integer (e.g., BIS γ=1.47, NMB γ=3-4).
   Qualitative properties (monotonicity, boundedness, synergy) are preserved.
   Quantitative sigmoid shape may differ slightly. See Exp 008 caveat. -/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Nociceptive balance: stimulus minus antinociception -/
noncomputable def nociBalance (N A : ℝ) : ℝ := N - A

/-- Nociceptive Response Index (sigmoid of positive balance) -/
noncomputable def nri (Emax balance C50 : ℝ) (γ : ℕ) : ℝ :=
  if balance ≤ 0 then 0
  else Emax * balance ^ γ / (balance ^ γ + C50 ^ γ)

/-- Simple linear pain score (0-10 scale) -/
noncomputable def painScore (stimulus threshold sensitivity : ℝ) : ℝ :=
  sensitivity * (stimulus - threshold)

-- ============================================================
-- Theorem 1: Sufficient analgesia → zero NRI
-- ============================================================

theorem sufficient_analgesia_zero_nri (Emax N A C50 : ℝ) (γ : ℕ)
    (h : A ≥ N) :
    nri Emax (nociBalance N A) C50 γ = 0 := by
  unfold nri nociBalance
  simp [show N - A ≤ 0 by linarith]

-- ============================================================
-- Theorem 2: No analgesia with stimulus → positive NRI
-- ============================================================

theorem stimulus_without_analgesia (Emax N C50 : ℝ) (γ : ℕ)
    (hEmax : Emax > 0) (hN : N > 0) (hC50 : C50 > 0) (hγ : γ ≥ 1) :
    nri Emax (nociBalance N 0) C50 γ > 0 := by
  unfold nri nociBalance
  simp only [sub_zero]
  rw [if_neg (by linarith : ¬N ≤ 0)]
  apply div_pos
  · exact mul_pos hEmax (pow_pos hN γ)
  · exact add_pos (pow_pos hN γ) (pow_pos hC50 γ)

-- ============================================================
-- Theorem 3: NRI is bounded by Emax
-- ============================================================

theorem nri_le_emax (Emax balance C50 : ℝ) (γ : ℕ)
    (hEmax : Emax > 0) (hC50 : C50 > 0) (hγ : γ ≥ 1) :
    nri Emax balance C50 γ ≤ Emax := by
  unfold nri
  split
  · linarith
  · rename_i h
    push_neg at h
    have hb : balance ^ γ > 0 := pow_pos h γ
    have hc : C50 ^ γ > 0 := pow_pos hC50 γ
    have hdenom : balance ^ γ + C50 ^ γ > 0 := add_pos hb hc
    rw [div_le_iff₀ hdenom]
    have : balance ^ γ ≤ balance ^ γ + C50 ^ γ := le_add_of_nonneg_right (le_of_lt hc)
    nlinarith

-- ============================================================
-- Theorem 4: More stimulus → higher NRI (when A fixed, balance > 0)
-- ============================================================

theorem more_stimulus_higher_balance (N₁ N₂ A : ℝ)
    (h : N₁ < N₂) :
    nociBalance N₁ A < nociBalance N₂ A := by
  unfold nociBalance; linarith

-- ============================================================
-- Theorem 5: More opioid → lower balance
-- ============================================================

theorem more_opioid_lower_balance (N A₁ A₂ : ℝ)
    (h : A₁ < A₂) :
    nociBalance N A₂ < nociBalance N A₁ := by
  unfold nociBalance; linarith

-- ============================================================
-- Theorem 6: Pain score is zero at threshold
-- ============================================================

theorem pain_zero_at_threshold (threshold sensitivity : ℝ) :
    painScore threshold threshold sensitivity = 0 := by
  unfold painScore; ring

-- ============================================================
-- Theorem 7: Pain score increases with stimulus
-- ============================================================

theorem pain_increases_with_stimulus (s₁ s₂ threshold sensitivity : ℝ)
    (hs : sensitivity > 0) (h : s₁ < s₂) :
    painScore s₁ threshold sensitivity < painScore s₂ threshold sensitivity := by
  unfold painScore; nlinarith

-- ============================================================
-- Theorem 8: Higher sensitivity → more pain for same stimulus
-- ============================================================

theorem higher_sensitivity_more_pain (stimulus threshold k₁ k₂ : ℝ)
    (hst : stimulus > threshold) (h : k₁ < k₂) :
    painScore stimulus threshold k₁ < painScore stimulus threshold k₂ := by
  unfold painScore; nlinarith

-- ============================================================
-- Theorem 9: Balance is antisymmetric
-- ============================================================

theorem balance_antisymmetric (N A : ℝ) :
    nociBalance N A = -nociBalance A N := by
  unfold nociBalance; ring

-- ============================================================
-- Theorem 10: Equal N and A → zero balance
-- ============================================================

theorem equal_stimulus_analgesia (N : ℝ) :
    nociBalance N N = 0 := by
  unfold nociBalance; ring

namespace StressDrive

/-- Bounds for the afferent drive before either temporal filter. -/
theorem attenuated {stimulus block attenuation : ℝ} (hs : 0 ≤ stimulus)
    (hb : block ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ attenuation) :
    stimulus * ((1 - block) / attenuation) ∈ Set.Icc 0 stimulus := by
  have hp : 0 < attenuation := by linarith
  exact ⟨mul_nonneg hs (div_nonneg (sub_nonneg.mpr hb.2) hp.le),
    mul_le_of_le_one_right hs ((div_le_one hp).mpr (by linarith [hb.1]))⟩

/-- A lag step stays inside a unit interval. Its residual after removal is
strictly positive for positive prior drive, despite zero current stimulus. -/
theorem lag_bounds {x y dt tau : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < dt) (ht : 0 < tau) :
    let z := x + dt / (tau + dt) * (y - x)
    z ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < x → 0 < z) := by
  have hp : 0 < tau + dt := by positivity
  dsimp
  rw [show x + dt / (tau + dt) * (y - x) = (tau*x + dt*y)/(tau+dt) by
    field_simp
    ring]
  have hn := mul_nonneg hd.le hy.1
  refine ⟨⟨div_nonneg (add_nonneg (mul_nonneg ht.le hx.1) hn) hp.le, (div_le_one hp).mpr ?_⟩, ?_⟩
  · exact add_le_add (mul_le_of_le_one_right ht.le hx.2) (mul_le_of_le_one_right hd.le hy.2)
  · intro h
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos ht h) hn) hp

end StressDrive
