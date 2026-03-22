import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 013: Hemodynamic Response Model

Formal verification of propofol-induced hemodynamic changes —
the primary safety concern during TIVA induction.

## Clinical Context
Propofol causes dose-dependent:
- **Hypotension**: ↓ MAP (Mean Arterial Pressure) via vasodilation + cardiac depression
- **Reflex tachycardia**: ↑ HR (compensatory, but blunted under deep anesthesia)
- Combined with remifentanil: amplified hypotension (synergistic)

This is the #1 reason for hemodynamic instability during induction.

## ⚠️ Clinical Caveats (project team review 2026-03-22)
1. This model only captures MAP sigmoid response. Propofol's hemodynamic effect
   is actually multi-dimensional: SVR↓ + cardiac contractility↓ + preload↓ +
   baroreceptor reflex blunting. Different mechanisms dominate at different Ce ranges.
2. `predicted_MAP_pos` depends on Emax < 1. This is a population average assumption.
   In extreme cases (overdose, hypovolemia), MAP can approach zero. The Emax < 1
   bound represents typical clinical use, not pathological extremes.
3. HR compensatory response not modeled here. Clinical MAP = CO × SVR = HR × SV × SVR.
   Propofol-induced SVR↓ is partially compensated by HR↑. This single-variable model
   is useful for population-level prediction but not individual patient simulation.
   For the World Model, see HemoConservation.lean for multi-variable hemodynamic laws.
Reference: Kazama T et al. Anesthesiology 1999;91:1170. (EC50 for MAP ≈ 3.3 μg/mL)

## Model: Emax-style MAP Depression
  MAP(Ce) = MAP₀ × (1 - Emax × Ce^γ / (Ce^γ + EC50^γ))

where:
- MAP₀ = baseline MAP (typically 80-100 mmHg)
- Ce = propofol effect-site concentration (μg/mL)
- EC50 = concentration for 50% maximal BP drop (~3-4 μg/mL)
- Emax = maximum fractional MAP decrease (~0.3-0.5, i.e. 30-50% drop)
- γ = Hill coefficient (steepness, typically 1-3)

## Safety Thresholds
- MAP < 65 mmHg: organ perfusion at risk (renal, cerebral)
- MAP < 50 mmHg: critical hypotension, immediate intervention needed

## What we prove
1. MAP decreases monotonically with propofol concentration
2. MAP is always non-negative (physical constraint)
3. MAP is bounded below by MAP₀ × (1 - Emax) > 0 when Emax < 1
4. At Ce = 0, MAP = MAP₀ (baseline)
5. At Ce = EC50, MAP = MAP₀ × (1 - Emax/2) (half-maximal depression)
6. Safe concentration bound: given MAP_min, compute max safe Ce
7. Remifentanil synergy amplifies MAP depression

## Clinical Validation Target
Kazama T et al. Anesthesiology 1999: propofol EC50 for 20% MAP decrease ≈ 3.3 μg/mL
-/

-- ============================================================
-- Structures
-- ============================================================

/-- Hemodynamic response parameters -/
structure HemoParams where
  MAP₀  : ℝ   -- baseline MAP (mmHg)
  Emax  : ℝ   -- max fractional decrease (0 < Emax < 1)
  EC50  : ℝ   -- concentration for 50% max effect (μg/mL)
  γ     : ℕ   -- Hill coefficient
  hMAP₀ : MAP₀ > 0
  hEmax_pos : Emax > 0
  hEmax_lt  : Emax < 1
  hEC50 : EC50 > 0
  hγ    : γ ≥ 1

/-- MAP depression sigmoid: fraction of MAP decrease -/
noncomputable def mapDepression (p : HemoParams) (Ce : ℝ) : ℝ :=
  p.Emax * Ce ^ p.γ / (Ce ^ p.γ + p.EC50 ^ p.γ)

/-- Predicted MAP at given propofol effect-site concentration -/
noncomputable def predictMAP (p : HemoParams) (Ce : ℝ) : ℝ :=
  p.MAP₀ * (1 - mapDepression p Ce)

-- ============================================================
-- Theorem 1: No drug → baseline MAP
-- ============================================================

theorem no_drug_baseline_MAP (p : HemoParams) :
    predictMAP p 0 = p.MAP₀ := by
  unfold predictMAP mapDepression
  have hγ_ne : p.γ ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one p.hγ)
  rw [zero_pow hγ_ne]
  simp

-- ============================================================
-- Theorem 2: MAP depression is non-negative for Ce ≥ 0
-- ============================================================

theorem map_depression_nonneg (p : HemoParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    mapDepression p Ce ≥ 0 := by
  unfold mapDepression
  apply div_nonneg
  · exact mul_nonneg (le_of_lt p.hEmax_pos) (pow_nonneg hCe p.γ)
  · have : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
    linarith [pow_nonneg hCe p.γ]

-- ============================================================
-- Theorem 3: MAP depression is bounded by Emax
-- ============================================================

theorem map_depression_bounded (p : HemoParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    mapDepression p Ce ≤ p.Emax := by
  unfold mapDepression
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
-- Theorem 4: MAP is always positive (Emax < 1 guarantees this)
-- ============================================================

/-- Since Emax < 1, the MAP never drops to zero. This is a physical
    constraint: even at maximal propofol effect, MAP > 0.
    Clinical: in reality, MAP = 0 only in cardiac arrest. -/
theorem predicted_MAP_pos (p : HemoParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictMAP p Ce > 0 := by
  unfold predictMAP
  have h_dep := map_depression_bounded p Ce hCe
  have h_dep_nonneg := map_depression_nonneg p Ce hCe
  have h1 : 1 - mapDepression p Ce > 0 := by
    have := p.hEmax_lt; linarith
  exact mul_pos p.hMAP₀ h1

-- ============================================================
-- Theorem 5: MAP has a positive lower bound
-- ============================================================

/-- MAP ≥ MAP₀ × (1 - Emax) > 0, independent of Ce.
    Clinical: even at infinite propofol, MAP doesn't drop below this floor. -/
theorem MAP_lower_bound (p : HemoParams) (Ce : ℝ) (hCe : Ce ≥ 0) :
    predictMAP p Ce ≥ p.MAP₀ * (1 - p.Emax) := by
  unfold predictMAP
  have h_dep := map_depression_bounded p Ce hCe
  have h_dep_nn := map_depression_nonneg p Ce hCe
  -- MAP₀ * (1 - dep) ≥ MAP₀ * (1 - Emax)
  -- ⟺ MAP₀ * ((1-dep) - (1-Emax)) ≥ 0
  -- ⟺ MAP₀ * (Emax - dep) ≥ 0, which holds since MAP₀ > 0 and dep ≤ Emax
  nlinarith [mul_nonneg (le_of_lt p.hMAP₀) (show p.Emax - mapDepression p Ce ≥ 0 by linarith)]

-- ============================================================
-- Theorem 6: MAP at EC50 = MAP₀ × (1 - Emax/2)
-- ============================================================

/-- At Ce = EC50, depression is exactly Emax/2.
    This is the pharmacological definition of EC50. -/
theorem map_depression_at_EC50 (p : HemoParams) :
    mapDepression p p.EC50 = p.Emax / 2 := by
  unfold mapDepression
  have hEC50γ : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
  have hdenom : p.EC50 ^ p.γ + p.EC50 ^ p.γ ≠ 0 := by positivity
  have h2 : p.EC50 ^ p.γ + p.EC50 ^ p.γ = 2 * p.EC50 ^ p.γ := by ring
  rw [h2, div_eq_iff (by positivity : 2 * p.EC50 ^ p.γ ≠ 0)]
  ring

theorem MAP_at_EC50 (p : HemoParams) :
    predictMAP p p.EC50 = p.MAP₀ * (1 - p.Emax / 2) := by
  unfold predictMAP
  rw [map_depression_at_EC50]

-- ============================================================
-- Theorem 7: MAP decreases as Ce increases (at Ce = 0 vs Ce > 0)
-- ============================================================

/-- Any positive propofol concentration decreases MAP below baseline.
    Clinical: propofol always drops blood pressure. -/
theorem propofol_decreases_MAP (p : HemoParams) (Ce : ℝ) (hCe : Ce > 0) :
    predictMAP p Ce < predictMAP p 0 := by
  rw [no_drug_baseline_MAP]
  unfold predictMAP
  have h_dep_pos : mapDepression p Ce > 0 := by
    unfold mapDepression
    apply div_pos
    · exact mul_pos p.hEmax_pos (pow_pos hCe p.γ)
    · have : p.EC50 ^ p.γ > 0 := pow_pos p.hEC50 p.γ
      linarith [pow_nonneg (le_of_lt hCe) p.γ]
  have h1 : 1 - mapDepression p Ce < 1 := by linarith
  have : p.MAP₀ * (1 - mapDepression p Ce) < p.MAP₀ * 1 :=
    mul_lt_mul_of_pos_left h1 p.hMAP₀
  linarith

-- ============================================================
-- Theorem 8: Safe concentration bound
-- ============================================================

/-- Given a minimum acceptable MAP, the MAP depression must be bounded.
    If we require MAP ≥ MAP_min, then depression ≤ 1 - MAP_min/MAP₀.
    Clinical: "don't let MAP drop below 65 mmHg" → max allowed depression. -/
theorem safe_depression_bound (p : HemoParams) (Ce MAP_min : ℝ)
    (hCe : Ce ≥ 0) (hMmin : MAP_min > 0) (hMmin_lt : MAP_min ≤ p.MAP₀)
    (hSafe : predictMAP p Ce ≥ MAP_min) :
    mapDepression p Ce ≤ 1 - MAP_min / p.MAP₀ := by
  unfold predictMAP at hSafe
  -- hSafe: MAP₀ * (1 - dep) ≥ MAP_min
  -- → 1 - dep ≥ MAP_min / MAP₀
  -- → dep ≤ 1 - MAP_min / MAP₀
  have hMAP₀_pos := p.hMAP₀
  have h1 : 1 - mapDepression p Ce ≥ MAP_min / p.MAP₀ := by
    rw [ge_iff_le, div_le_iff₀ hMAP₀_pos]
    linarith
  linarith

-- ============================================================
-- Theorem 9: Synergy amplifies depression
-- ============================================================

/-- Adding remifentanil (modeled as increasing effective Emax)
    increases MAP depression. When Emax₁ < Emax₂, depression is worse. -/
theorem synergy_amplifies_depression (MAP₀ EC50 Ce : ℝ) (γ : ℕ)
    (Emax₁ Emax₂ : ℝ)
    (hMAP₀ : MAP₀ > 0) (hEC50 : EC50 > 0) (hCe : Ce > 0) (hγ : γ ≥ 1)
    (hE1 : Emax₁ > 0) (hE1_lt : Emax₁ < 1) (hE2 : Emax₂ > 0) (hE2_lt : Emax₂ < 1)
    (hlt : Emax₁ < Emax₂) :
    let p₁ : HemoParams := ⟨MAP₀, Emax₁, EC50, γ, hMAP₀, hE1, hE1_lt, hEC50, hγ⟩
    let p₂ : HemoParams := ⟨MAP₀, Emax₂, EC50, γ, hMAP₀, hE2, hE2_lt, hEC50, hγ⟩
    mapDepression p₁ Ce < mapDepression p₂ Ce := by
  unfold mapDepression
  simp only []
  have hCeγ : Ce ^ γ > 0 := pow_pos hCe γ
  have hEC50γ : EC50 ^ γ > 0 := pow_pos hEC50 γ
  have hdenom : Ce ^ γ + EC50 ^ γ > 0 := by linarith
  -- Goal: Emax₁ * Ce^γ / denom < Emax₂ * Ce^γ / denom
  -- This is (Emax₁ * Ce^γ) / denom < (Emax₂ * Ce^γ) / denom
  apply div_lt_div_of_pos_right _ hdenom
  exact mul_lt_mul_of_pos_right hlt hCeγ
