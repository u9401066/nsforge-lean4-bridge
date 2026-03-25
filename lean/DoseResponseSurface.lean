/-
  DoseResponseSurface.lean — Dose-Response Surface & Combination Index

  Formalizes the mathematical framework for analyzing drug combination
  effects using 3D isobolograms, combination index (CI), Loewe additivity,
  and Bliss independence models.

  Key concepts:
  - Single-drug Emax (hyperbolic) dose-response model
  - Combination Index (CI): CI = d₁/D₁ + d₂/D₂
  - Loewe additivity: CI = 1 (reference model for no interaction)
  - Bliss independence: E_combo = E₁ + E₂ - E₁ × E₂
  - CI < 1 → synergy, CI = 1 → additivity, CI > 1 → antagonism
  - Isobole geometry: linear under Loewe additivity
  - Monotonicity of single-drug effect with respect to dose

  Clinical relevance:
  - Isobolograms are the gold standard for visualizing drug interactions
  - CI (Chou-Talalay method) quantifies synergy/antagonism
  - Loewe additivity assumes drugs are "dilutions of each other"
  - Bliss independence assumes drugs act on independent targets
  - In anesthesia: propofol + remifentanil exhibits synergy (CI < 1)

  References:
  - Chou TC. Pharmacol Rev 2006;58:621-681 (Combination Index theory)
  - Greco WR et al. Pharmacol Rev 1995;47:331-385 (Isobologram analysis)
  - Loewe S. Arzneimittelforschung 1953;3:285-290 (Loewe additivity)
  - Bliss CI. Ann Appl Biol 1939;26:585-615 (Bliss independence)
  - Minto CF et al. Anesthesiology 2000;92:1603-1616 (Response surfaces)
-/
import Mathlib

-- ============================================================
-- Definitions
-- ============================================================

/-- Single-drug Emax (hyperbolic) dose-response model.
    E(d) = Emax × d / (d + ED50)
    where Emax = maximum effect, d = dose, ED50 = dose for 50% effect. -/
noncomputable def singleDrugEffect (Emax d ED50 : ℝ) : ℝ :=
  Emax * d / (d + ED50)

/-- Combination Index (Chou-Talalay).
    CI = d₁/D₁ + d₂/D₂
    where d₁, d₂ are combination doses and D₁, D₂ are equipotent
    single-drug doses producing the same effect level. -/
noncomputable def combinationIndex (d₁ D₁ d₂ D₂ : ℝ) : ℝ :=
  d₁ / D₁ + d₂ / D₂

/-- Bliss independence model for combined drug effect.
    E_combo = E₁ + E₂ - E₁ × E₂
    Assumes the two drugs act on statistically independent targets.
    Equivalently: E_combo = 1 - (1 - E₁)(1 - E₂). -/
noncomputable def blissIndependence (E₁ E₂ : ℝ) : ℝ :=
  E₁ + E₂ - E₁ * E₂

-- ============================================================
-- Theorem 1: No drug → no effect
-- ============================================================

/-- With zero dose, the single-drug Emax model predicts zero effect. -/
theorem no_drug_no_effect (Emax ED50 : ℝ) :
    singleDrugEffect Emax 0 ED50 = 0 := by
  unfold singleDrugEffect
  simp

-- ============================================================
-- Theorem 2: At ED50, effect = Emax / 2
-- ============================================================

/-- At dose equal to ED50, the effect is exactly half-maximal.
    This is the defining property of ED50. -/
theorem effect_at_ED50 (Emax ED50 : ℝ) (hED50 : ED50 ≠ 0) :
    singleDrugEffect Emax ED50 ED50 = Emax / 2 := by
  unfold singleDrugEffect
  have h : ED50 + ED50 ≠ 0 := by
    intro heq
    have : ED50 = 0 := by linarith
    exact hED50 this
  field_simp [h]
  ring

-- ============================================================
-- Theorem 3: Effect is non-negative for non-negative inputs
-- ============================================================

/-- The Emax model produces non-negative effects when Emax, dose,
    and ED50 are all non-negative with ED50 > 0. -/
theorem effect_nonneg (Emax d ED50 : ℝ) (hEmax : 0 ≤ Emax) (hd : 0 ≤ d)
    (hED50 : ED50 > 0) : singleDrugEffect Emax d ED50 ≥ 0 := by
  unfold singleDrugEffect
  apply div_nonneg
  · exact mul_nonneg hEmax hd
  · linarith

-- ============================================================
-- Theorem 4: Effect is strictly bounded by Emax
-- ============================================================

/-- The single-drug effect never reaches Emax (asymptotic bound).
    For any finite dose d ≥ 0 with ED50 > 0, E(d) < Emax. -/
theorem effect_bounded (Emax d ED50 : ℝ) (hEmax : Emax > 0) (hd : 0 ≤ d)
    (hED50 : ED50 > 0) : singleDrugEffect Emax d ED50 < Emax := by
  unfold singleDrugEffect
  have hden : d + ED50 > 0 := by linarith
  rw [div_lt_iff₀ hden]
  nlinarith

-- ============================================================
-- Theorem 5: Effect is monotonically increasing with dose
-- ============================================================

/-- Higher dose → greater effect (monotonicity of Emax model).
    This reflects the fundamental pharmacological dose-response
    relationship: increasing drug concentration increases effect. -/
theorem effect_monotone (Emax d₁ d₂ ED50 : ℝ) (hEmax : Emax > 0)
    (hd₁ : d₁ ≥ 0) (hd₂ : d₂ > d₁) (hED50 : ED50 > 0) :
    singleDrugEffect Emax d₁ ED50 < singleDrugEffect Emax d₂ ED50 := by
  unfold singleDrugEffect
  have h1 : d₁ + ED50 > 0 := by linarith
  have h2 : d₂ + ED50 > 0 := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  -- Goal: Emax * d₁ * (d₂ + ED50) < Emax * d₂ * (d₁ + ED50)
  -- Expands to: Emax * d₁ * d₂ + Emax * d₁ * ED50 < Emax * d₂ * d₁ + Emax * d₂ * ED50
  -- Simplifies to: Emax * d₁ * ED50 < Emax * d₂ * ED50
  -- i.e., Emax * ED50 * (d₂ - d₁) > 0
  have key : Emax * ED50 * (d₂ - d₁) > 0 := mul_pos (mul_pos hEmax hED50) (by linarith)
  nlinarith [key]

-- ============================================================
-- Theorem 6: Single-drug limit — CI = 1 when only one drug used
-- ============================================================

/-- When using only drug 1 at its equipotent dose (d₂ = 0),
    the combination index equals 1 (additive reference).
    This is the boundary condition of the isobologram. -/
theorem ci_single_drug (D₁ D₂ : ℝ) (hD₁ : D₁ ≠ 0) :
    combinationIndex D₁ D₁ 0 D₂ = 1 := by
  unfold combinationIndex
  simp [div_self hD₁]

-- ============================================================
-- Theorem 7: Loewe additivity — parametric isobole gives CI = 1
-- ============================================================

/-- Under Loewe additivity, the parametric combination
    (d₁, d₂) = (t × D₁, (1-t) × D₂) always yields CI = 1.
    This defines the additive isobole — the reference line in
    an isobologram against which synergy/antagonism is judged. -/
theorem loewe_isobole_ci (t D₁ D₂ : ℝ) (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0) :
    combinationIndex (t * D₁) D₁ ((1 - t) * D₂) D₂ = 1 := by
  unfold combinationIndex
  field_simp
  ring

-- ============================================================
-- Theorem 8: Isobole linearity under Loewe additivity
-- ============================================================

/-- Under Loewe additivity (CI = 1), the isobole is a straight line:
    d₂ = D₂ × (1 - d₁/D₁).
    This linear relationship between d₁ and d₂ in the 2D dose plane
    is the hallmark of Loewe additivity. Concave isoboles (below the
    line) indicate synergy; convex isoboles indicate antagonism. -/
theorem isobole_linear (d₁ D₁ d₂ D₂ : ℝ) (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    (hCI : combinationIndex d₁ D₁ d₂ D₂ = 1) :
    d₂ = D₂ * (1 - d₁ / D₁) := by
  unfold combinationIndex at hCI
  field_simp [hD₁, hD₂] at hCI ⊢
  linarith

-- ============================================================
-- Theorem 9: Bliss independence — no drug → no effect
-- ============================================================

/-- When neither drug has any effect, the Bliss combination
    also predicts zero effect. -/
theorem bliss_no_drug : blissIndependence 0 0 = 0 := by
  unfold blissIndependence; ring

-- ============================================================
-- Theorem 10: Bliss independence is symmetric
-- ============================================================

/-- The order of drugs does not matter in the Bliss model.
    This reflects the commutativity of independent events. -/
theorem bliss_symmetry (E₁ E₂ : ℝ) :
    blissIndependence E₁ E₂ = blissIndependence E₂ E₁ := by
  unfold blissIndependence; ring

-- ============================================================
-- Theorem 11: Bliss combination exceeds each drug alone
-- ============================================================

/-- Under Bliss independence, the combined effect exceeds
    the effect of drug 1 alone, provided drug 2 has a positive
    effect and drug 1's effect is less than maximal.
    This is because E₂ × (1 - E₁) > 0. -/
theorem bliss_exceeds_single (E₁ E₂ : ℝ) (hE₁ : E₁ < 1) (hE₂ : 0 < E₂) :
    blissIndependence E₁ E₂ > E₁ := by
  unfold blissIndependence
  nlinarith

-- ============================================================
-- Theorem 12: Bliss combination is bounded in [0, 1]
-- ============================================================

/-- When individual effects are in [0, 1], the Bliss combination
    is also in [0, 1]. This reflects the probabilistic interpretation:
    E_combo = 1 - (1 - E₁)(1 - E₂), and probabilities remain in [0,1].
    This boundedness is essential for the 3D response surface to be
    well-defined on the unit cube. -/
theorem bliss_bounded (E₁ E₂ : ℝ) (h1 : 0 ≤ E₁) (h2 : E₁ ≤ 1)
    (h3 : 0 ≤ E₂) (h4 : E₂ ≤ 1) :
    0 ≤ blissIndependence E₁ E₂ ∧ blissIndependence E₁ E₂ ≤ 1 := by
  unfold blissIndependence
  constructor <;> nlinarith
