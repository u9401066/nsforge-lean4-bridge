import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Experiment 086: Two-Compartment Analytical Solution

Formal verification of the biexponential analytical solution for
IV bolus two-compartment pharmacokinetics.

## Clinical Context
- Model: Two-compartment open model (IV bolus)
- Solution: C(t) = A·e^{-αt} + B·e^{-βt}
- α, β are macro rate constants (hybrid constants)

## Key Relationships
- α + β = k₁₂ + k₂₁ + k₁₀  (trace of rate matrix)
- α · β = k₂₁ · k₁₀           (determinant of rate matrix)
- α > β                        (distribution faster than elimination)
- A + B = Dose / V₁            (initial condition)
- AUC = A/α + B/β
- Vss = V₁ · (1 + k₁₂/k₂₁)

## Assumptions
- All rate constants > 0
- α > β > 0
- A > 0, B > 0
- Dose > 0, V₁ > 0
-/

-- ============================================================
-- Structure: Macro-constant parameters
-- ============================================================

/-- Micro-constant parameters for a two-compartment model -/
structure MicroParams where
  k₁₀ : ℝ  -- elimination rate constant
  k₁₂ : ℝ  -- central → peripheral transfer
  k₂₁ : ℝ  -- peripheral → central transfer
  V₁  : ℝ  -- central volume of distribution
  hk₁₀ : k₁₀ > 0
  hk₁₂ : k₁₂ > 0
  hk₂₁ : k₂₁ > 0
  hV₁  : V₁ > 0

/-- Macro-constant (hybrid) parameters for the biexponential solution -/
structure MacroParams where
  α : ℝ    -- fast (distribution) rate constant
  β : ℝ    -- slow (elimination) rate constant
  A : ℝ    -- coefficient for α phase
  B : ℝ    -- coefficient for β phase
  hα : α > 0
  hβ : β > 0
  hA : A > 0
  hB : B > 0
  hαβ : α > β  -- distribution faster than elimination

-- ============================================================
-- Definitions
-- ============================================================

/-- The trace (sum) of macro rate constants from micro constants -/
noncomputable def traceSum (p : MicroParams) : ℝ :=
  p.k₁₂ + p.k₂₁ + p.k₁₀

/-- The determinant product of macro rate constants from micro constants -/
noncomputable def detProduct (p : MicroParams) : ℝ :=
  p.k₂₁ * p.k₁₀

/-- Biexponential concentration at time t -/
noncomputable def biexpConc (m : MacroParams) (t : ℝ) : ℝ :=
  m.A * Real.exp (-m.α * t) + m.B * Real.exp (-m.β * t)

/-- AUC (area under the curve) for biexponential -/
noncomputable def auc (m : MacroParams) : ℝ :=
  m.A / m.α + m.B / m.β

/-- Volume of distribution at steady state -/
noncomputable def vss (p : MicroParams) : ℝ :=
  p.V₁ * (1 + p.k₁₂ / p.k₂₁)

/-- Half-life from a rate constant: t½ = ln 2 / k -/
noncomputable def halfLife (k : ℝ) : ℝ :=
  Real.log 2 / k

-- ============================================================
-- Theorem 1: Initial condition (C(0) = A + B)
-- ============================================================

/-- At t = 0, biexponential concentration equals A + B -/
theorem conc_at_zero (m : MacroParams) :
    biexpConc m 0 = m.A + m.B := by
  simp [biexpConc, mul_zero, Real.exp_zero]

-- ============================================================
-- Theorem 2: Initial condition matches Dose/V₁
-- ============================================================

/-- Initial concentration equals Dose / V₁ -/
theorem initial_condition (m : MacroParams) (D V₁ : ℝ) (_hV₁ : V₁ > 0)
    (h : m.A + m.B = D / V₁) :
    biexpConc m 0 = D / V₁ := by
  rw [conc_at_zero]
  exact h

-- ============================================================
-- Theorem 3: Concentration is positive for t ≥ 0
-- ============================================================

/-- Biexponential concentration is positive for all t ≥ 0 -/
theorem conc_pos (m : MacroParams) (t : ℝ) (_ht : t ≥ 0) :
    biexpConc m t > 0 := by
  unfold biexpConc
  have hexp1 : Real.exp (-m.α * t) > 0 := Real.exp_pos _
  have hexp2 : Real.exp (-m.β * t) > 0 := Real.exp_pos _
  have h1 : m.A * Real.exp (-m.α * t) > 0 := mul_pos m.hA hexp1
  have h2 : m.B * Real.exp (-m.β * t) > 0 := mul_pos m.hB hexp2
  linarith

-- ============================================================
-- Theorem 4: AUC is positive
-- ============================================================

/-- AUC is strictly positive -/
theorem auc_pos (m : MacroParams) : auc m > 0 := by
  unfold auc
  have h1 : m.A / m.α > 0 := div_pos m.hA m.hα
  have h2 : m.B / m.β > 0 := div_pos m.hB m.hβ
  linarith

-- ============================================================
-- Theorem 5: Half-life ordering (t½α < t½β when α > β)
-- ============================================================

/-- Distribution half-life is shorter than elimination half-life -/
theorem halflife_ordering (m : MacroParams) :
    halfLife m.α < halfLife m.β := by
  unfold halfLife
  have hlog2 : Real.log 2 > 0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact div_lt_div_of_pos_left hlog2 m.hβ m.hαβ

-- ============================================================
-- Theorem 6: Vss > V₁ (steady-state volume exceeds central volume)
-- ============================================================

/-- Volume of distribution at steady state exceeds central volume -/
theorem vss_gt_v1 (p : MicroParams) : vss p > p.V₁ := by
  unfold vss
  have hfrac : p.k₁₂ / p.k₂₁ > 0 := div_pos p.hk₁₂ p.hk₂₁
  have h1 : 1 + p.k₁₂ / p.k₂₁ > 1 := by linarith
  calc p.V₁ = p.V₁ * 1 := by ring
    _ < p.V₁ * (1 + p.k₁₂ / p.k₂₁) := by exact mul_lt_mul_of_pos_left h1 p.hV₁

-- ============================================================
-- Theorem 7: Trace sum is positive
-- ============================================================

/-- The trace (sum of micro constants) is positive -/
theorem trace_pos (p : MicroParams) : traceSum p > 0 := by
  unfold traceSum
  linarith [p.hk₁₂, p.hk₂₁, p.hk₁₀]

-- ============================================================
-- Theorem 8: Determinant product is positive
-- ============================================================

/-- The determinant (k₂₁ · k₁₀) is positive -/
theorem det_pos (p : MicroParams) : detProduct p > 0 := by
  unfold detProduct
  exact mul_pos p.hk₂₁ p.hk₁₀

-- ============================================================
-- Theorem 9: Vss ratio formula
-- ============================================================

/-- Vss / V₁ = 1 + k₁₂/k₂₁ -/
theorem vss_ratio (p : MicroParams) :
    vss p / p.V₁ = 1 + p.k₁₂ / p.k₂₁ := by
  unfold vss
  exact mul_div_cancel_left₀ _ (ne_of_gt p.hV₁)

-- ============================================================
-- Theorem 10: Concentration decreasing property
--   If α > 0, β > 0, then e^{-αt₂} < e^{-αt₁} for t₁ < t₂
--   Implies biexponential is decreasing
-- ============================================================

/-- Biexponential concentration at t₂ < concentration at t₁ when t₁ < t₂ -/
theorem conc_decreasing (m : MacroParams) (t₁ t₂ : ℝ)
    (_ht₁ : t₁ ≥ 0) (h : t₁ < t₂) :
    biexpConc m t₂ < biexpConc m t₁ := by
  unfold biexpConc
  have hαt : -m.α * t₁ > -m.α * t₂ := by nlinarith [m.hα]
  have hβt : -m.β * t₁ > -m.β * t₂ := by nlinarith [m.hβ]
  have hexp_α : Real.exp (-m.α * t₂) < Real.exp (-m.α * t₁) :=
    Real.exp_lt_exp.mpr hαt
  have hexp_β : Real.exp (-m.β * t₂) < Real.exp (-m.β * t₁) :=
    Real.exp_lt_exp.mpr hβt
  have h1 : m.A * Real.exp (-m.α * t₂) < m.A * Real.exp (-m.α * t₁) := by
    exact mul_lt_mul_of_pos_left hexp_α m.hA
  have h2 : m.B * Real.exp (-m.β * t₂) < m.B * Real.exp (-m.β * t₁) := by
    exact mul_lt_mul_of_pos_left hexp_β m.hB
  linarith

-- Model SHA-256 cc75b66dcb4d3670a8b026b682ce20733e1a2acd9395f0d812cbe06f2629f773
namespace BiexpExport
namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := ((x2 * (Real.exp (((0 : ℝ) - x0) * x4))) + (x3 * (Real.exp (((0 : ℝ) - x1) * x4))))
def admissible (x0 x1 x2 x3 x4 : ℝ) : Prop := (x0 > x1) ∧ (x1 > (0 : ℝ)) ∧ (x2 > (0 : ℝ)) ∧ (x3 > (0 : ℝ)) ∧ (x4 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := (x3 = (((value x0 x1 x2 x3 x4) - (x2 * (Real.exp (((0 : ℝ) - x0) * x4)))) * (Real.exp (x1 * x4))))
end NSForgeExport

open NSForgeExport

theorem as_curve (m : MacroParams) (t : ℝ) :
    value m.α m.β m.A m.B t = biexpConc m t := by
  simp [value, biexpConc]

theorem solves_curve (m : MacroParams) (t : ℝ) (ht : t ≥ 0) :
    admissible m.α m.β m.A m.B t ∧ satisfies m.α m.β m.A m.B t ∧
    0 < value m.α m.β m.A m.B t := by
  refine ⟨⟨m.hαβ, m.hβ, m.hA, m.hB, ht⟩, ?_, ?_⟩
  · unfold satisfies value
    rw [add_sub_cancel_left, mul_assoc, ← Real.exp_add]
    simp [neg_mul]
  · rw [as_curve]
    exact conc_pos m t ht

/-- Exact samples at 0, h, 2h distinguish the two modes from one exponential. -/
theorem contrast (m : MacroParams) (h : ℝ) (hh : 0 < h) :
    0 < biexpConc m 0 * biexpConc m (2*h) - (biexpConc m h)^2 := by
  have sep := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg m.hαβ) hh)
  calc
    0 < m.A*m.B*(Real.exp (-m.β*h) - Real.exp (-m.α*h))^2 :=
      mul_pos (mul_pos m.hA m.hB) (pow_pos (sub_pos.mpr sep) 2)
    _ = _ := by
      rw [conc_at_zero]
      unfold biexpConc
      rw [show -m.α*(2*h) = -m.α*h + -m.α*h by ring,
          show -m.β*(2*h) = -m.β*h + -m.β*h by ring, Real.exp_add, Real.exp_add]
      ring

/-- Four exact samples of a geometric mixture recover the root sum and product
    after division by the nonzero contrast. No floating-point guarantee. -/
theorem recurrence (a b x y : ℝ) (s : ℕ → ℝ)
    (hs : ∀ n, s n = a*x^n + b*y^n) :
    s 0*s 3 - s 1*s 2 = (s 0*s 2 - (s 1)^2)*(x+y) ∧
    s 1*s 3 - (s 2)^2 = (s 0*s 2 - (s 1)^2)*(x*y) := by
  rw [hs, hs, hs, hs]
  constructor <;> ring

/-- Peripheral amount divided by central volume, not a tissue concentration. -/
noncomputable def peripheral (m : MacroParams) (p : MicroParams) (t : ℝ) : ℝ :=
  (m.A*(p.k₁₀+p.k₁₂-m.α)*Real.exp (-m.α*t) +
   m.B*(p.k₁₀+p.k₁₂-m.β)*Real.exp (-m.β*t)) / p.k₂₁

theorem peripheral_initial (m : MacroParams) (p : MicroParams)
    (slope : m.A*m.α + m.B*m.β = (p.k₁₀+p.k₁₂)*(m.A+m.B)) :
    peripheral m p 0 = 0 := by
  simp only [peripheral, mul_zero, Real.exp_zero, mul_one]
  rw [show m.A*(p.k₁₀+p.k₁₂-m.α) + m.B*(p.k₁₀+p.k₁₂-m.β) = 0 by linarith, zero_div]

/-- Conditional on the characteristic polynomial identities. Both states
    use the same volume scale, so their sum loses only central elimination. -/
theorem exchange_ode (m : MacroParams) (p : MicroParams) (t : ℝ)
    (tr : m.α + m.β = traceSum p) (det : m.α*m.β = detProduct p) :
    HasDerivAt (biexpConc m)
      (-(p.k₁₀+p.k₁₂)*biexpConc m t + p.k₂₁*peripheral m p t) t ∧
    HasDerivAt (peripheral m p)
      (p.k₁₂*biexpConc m t - p.k₂₁*peripheral m p t) t := by
  have de (k : ℝ) : HasDerivAt (fun s => Real.exp (-k*s)) (Real.exp (-k*t)* -k) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-k)).exp
  have hn := ne_of_gt p.hk₂₁
  unfold traceSum at tr
  unfold detProduct at det
  constructor
  · unfold biexpConc peripheral
    convert ((de m.α).const_mul m.A).add ((de m.β).const_mul m.B) using 1
    field_simp
    ring
  · unfold biexpConc peripheral
    convert (((de m.α).const_mul (m.A*(p.k₁₀+p.k₁₂-m.α))).add
      ((de m.β).const_mul (m.B*(p.k₁₀+p.k₁₂-m.β)))).div_const p.k₂₁ using 1
    rw [mul_div_cancel₀ _ hn, eq_div_iff hn]
    linear_combination m.A * Real.exp (-m.α*t) * (det - m.α * tr) +
      m.B * Real.exp (-m.β*t) * (det - m.β * tr)

theorem samples (m : MacroParams) (h : ℝ) (n : ℕ) :
    biexpConc m (n*h) = m.A * Real.exp (-m.α*h)^n + m.B * Real.exp (-m.β*h)^n := by
  unfold biexpConc
  rw [show -m.α*(n*h) = n*(-m.α*h) by ring, show -m.β*(n*h) = n*(-m.β*h) by ring,
    Real.exp_nat_mul, Real.exp_nat_mul]

end BiexpExport

/-! ## Serial filters and the observable response
These facts concern uniformly indexed linear readouts. They do not attribute a
filter to a specific drug, tissue or instrument. The signed coefficients below
need not be positive compartment weights. -/

namespace CascadeOrder

namespace NSForgeExport
noncomputable def value (x0 x1 x2 : ℝ) : ℝ := ((((0 : ℝ) - x0) * x1) * (x2 ^ (2 : ℕ)))
def admissible (x0 x1 x2 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x0 < (1 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x1 < (1 : ℝ)) ∧ (x2 > (0 : ℝ))
def satisfies (x0 x1 x2 : ℝ) : Prop := ((value x0 x1 x2) = (((x2 * x2) * (((x0 ^ (2 : ℕ)) + (x0 * x1)) + (x1 ^ (2 : ℕ)))) - ((x2 * (x0 + x1)) ^ (2 : ℕ))))
end NSForgeExport

open NSForgeExport

/-- Pulse response after the first observation. Both stages start at zero, the first
    decays geometrically and the second consumes the current first stage.
    g = (1-a)*(1-b) for the normalized cascade; a common output scale is allowed. -/
def Pulse (s : ℕ → ℝ) (a b g : ℝ) : Prop :=
  s 0 = g ∧ ∀ n, s (n+1) = b * s n + g * a^(n+1)

/-- No positivity assumption on the mixture weights. Distinct poles only. -/
theorem asMixture (s : ℕ → ℝ) (a b g : ℝ) (hab : a ≠ b) (hp : Pulse s a b g) :
    ∀ n, s n = (g*a/(a-b))*a^n + (-g*b/(a-b))*b^n := by
  have hn : a-b ≠ 0 := sub_ne_zero.mpr hab
  intro n
  induction n with
  | zero =>
    rw [hp.1, pow_zero, pow_zero]
    field_simp
    ring
  | succ n ih =>
    rw [hp.2, ih, pow_succ, pow_succ]
    field_simp
    ring

/-- Specialize the existing four-sample recurrence to the signed cascade. -/
theorem recover (s : ℕ → ℝ) (a b g : ℝ) (hab : a ≠ b) (hp : Pulse s a b g) :
    s 0*s 3 - s 1*s 2 = (s 0*s 2 - (s 1)^2)*(a+b) ∧
    s 1*s 3 - (s 2)^2 = (s 0*s 2 - (s 1)^2)*(a*b) :=
  BiexpExport.recurrence _ _ _ _ s (asMixture s a b g hab hp)

/-- Sign even for repeated poles. Valid for the specified timing convention. -/
theorem sign (s : ℕ → ℝ) (a b g : ℝ) (hs : Pulse s a b g)
    (h : admissible a b g) :
    satisfies a b g ∧ s 0*s 2 - (s 1)^2 = value a b g ∧ s 0*s 2 - (s 1)^2 < 0 := by
  have h0 := hs.1
  have h1 : s 1 = b * s 0 + g * a := by simpa using hs.2 0
  have h2 : s 2 = b * s 1 + g * a^2 := hs.2 1
  have eq : s 0*s 2 - (s 1)^2 = value a b g := by
    rw [h2,h1,h0]
    unfold value
    ring
  refine ⟨?_, eq, ?_⟩
  · unfold satisfies value
    ring
  · rw [eq]
    unfold value
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h.1) h.2.2.1)
      (pow_pos h.2.2.2.2 2)

/-- Three uncertain readings, equally spaced. The scale is free and the
    nonnegative ratio may be one. The box is Cartesian, without correlations. -/
def Fits (pl pu ql qu rl ru : ℝ) : Prop :=
  ∃ c t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ Set.Icc pl pu ∧
    c*t ∈ Set.Icc ql qu ∧ c*t^2 ∈ Set.Icc rl ru

/-- Necessary and sufficient even with unequal errors. Interpolate between
    the smallest and largest ordered endpoint products on the feasible box. -/
theorem boxIff {pl pu ql qu rl ru : ℝ} (hp : pl ≤ pu) (hq : ql ≤ qu) (hr : rl ≤ ru)
    (hp0 : 0 < pl) (hq0 : 0 ≤ ql) (hr0 : 0 ≤ rl) :
    Fits pl pu ql qu rl ru ↔
      rl ≤ pu ∧ max pl rl * rl ≤ qu^2 ∧ ql^2 ≤ pu * min ru pu := by
  constructor
  · rintro ⟨p, t, ⟨ht, ht'⟩, ⟨hpl, hpu⟩, ⟨hql, hqu⟩, ⟨hrl, hru⟩⟩
    have p0 := hp0.le.trans hpl
    have rt : p*t^2 ≤ p := by
      exact mul_le_of_le_one_right p0 (by nlinarith)
    have eq : p*(p*t^2) = (p*t)^2 := by ring
    refine ⟨hrl.trans (rt.trans hpu), ?_, ?_⟩
    · calc
        _ ≤ p*(p*t^2) := mul_le_mul (max_le hpl (hrl.trans rt)) hrl hr0 p0
        _ = (p*t)^2 := eq
        _ ≤ _ := pow_le_pow_left₀ (hq0.trans hql) hqu 2
    · calc
        _ ≤ (p*t)^2 := pow_le_pow_left₀ hq0 hql 2
        _ = p*(p*t^2) := eq.symm
        _ ≤ _ := mul_le_mul hpu (le_min hru (rt.trans hpu)) (hr0.trans hrl) (p0.trans hpu)
  · rintro ⟨hc, hmin, hmax⟩
    let a := max pl rl
    let b := min ru pu
    have ha : a ≤ pu := max_le hp hc
    have hb : rl ≤ b := le_min hr hc
    let f := fun x : ℝ =>
      (a+x*(pu-a))*(rl+x*(b-rl)) - (qu-x*(qu-ql))^2
    have hf : ContinuousOn f (Set.Icc 0 1) := by unfold f; fun_prop
    have h0 : f 0 ≤ 0 := by simpa [f, a] using sub_nonpos.mpr hmin
    have h1 : 0 ≤ f 1 := by
      dsimp [f]
      rw [one_mul, one_mul, one_mul, add_sub_cancel, add_sub_cancel, sub_sub_cancel]
      exact sub_nonneg.mpr hmax
    obtain ⟨x, ⟨hx, hx'⟩, he⟩ := intermediate_value_Icc zero_le_one hf ⟨h0, h1⟩
    let p := a+x*(pu-a)
    let r := rl+x*(b-rl)
    let q := qu-x*(qu-ql)
    have pp : p ∈ Set.Icc a pu := by
      dsimp [p]
      constructor <;> nlinarith
    have rr : r ∈ Set.Icc rl b := by
      dsimp [r]
      constructor <;> nlinarith
    have qq : q ∈ Set.Icc ql qu := by
      dsimp [q]
      constructor <;> nlinarith
    have cross : r ≤ p := by
      have hleft : rl ≤ a := le_max_right _ _
      have hright : b ≤ pu := min_le_right _ _
      dsimp [p, r]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hleft),
        mul_nonneg hx (sub_nonneg.mpr hright)]
    have hpr : p*r = q^2 := sub_eq_zero.mp he
    have hpl : pl ≤ p := (le_max_left _ _).trans pp.1
    have p0 := hp0.trans_le hpl
    have q0 := hq0.trans qq.1
    have hqp : q ≤ p := by nlinarith [mul_le_mul_of_nonneg_left cross p0.le]
    refine ⟨p, q/p, ⟨div_nonneg q0 p0.le, (div_le_one p0).mpr hqp⟩, ⟨hpl, pp.2⟩, ?_, ?_⟩
    · rwa [mul_div_cancel₀ _ p0.ne']
    · have identity : p*(q/p)^2 = r := by field_simp; nlinarith
      rw [identity]
      exact ⟨rr.1, rr.2.trans (min_le_left _ _)⟩

/-- Sharp common absolute error on the first three samples for the normalized
    poles 1/4 and 3/4. No claim about later readings or a correlated error set. -/
theorem pulseThreshold {e : ℝ} (he : 0 ≤ e) :
    Fits (3/16-e) (3/16+e) (3/16-e) (3/16+e) (39/256-e) (39/256+e) ↔ 9/976 ≤ e := by
  constructor
  · intro h
    by_contra! he'
    have bound := (boxIff (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) |>.mp h).2.2
    rw [min_eq_left (by linarith)] at bound
    nlinarith
  · intro h
    exact ⟨12/61, 29/32, ⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩


namespace Order

/- Argument order for the second NSForge export is a, b, previous output,
   output before that, current input. The two hidden memories start at zero. -/
namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 x4 : ℝ) : ℝ := (((((0 : ℝ) - x0) * ((x1 * x3) - x2)) + (x1 * x2)) + ((x4 * (x0 - (1 : ℝ))) * (x1 - (1 : ℝ))))
def admissible (x0 x1 _x2 _x3 _x4 : ℝ) : Prop := (x0 > (0 : ℝ)) ∧ (x0 < (1 : ℝ)) ∧ (x1 > (0 : ℝ)) ∧ (x1 < (1 : ℝ))
def satisfies (x0 x1 x2 x3 x4 : ℝ) : Prop := ((value x0 x1 x2 x3 x4) = (((x1 * x2) + (x0 * (x2 - (x1 * x3)))) + ((((1 : ℝ) - x1) * ((1 : ℝ) - x0)) * x4)))
end NSForgeExport

open NSForgeExport

def Chain (a b : ℝ) (u x y : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ y 0 = 0 ∧ (∀ n, x (n+1) = a * x n + (1-a) * u n) ∧
    ∀ n, y (n+1) = b * y n + (1-b) * x (n+1)

/-- The two-stage chain satisfies the emitted equation when the middle
    state is eliminated. No observation of that state is needed. -/
theorem eliminate {a b : ℝ} {u x y : ℕ → ℝ} (h : Chain a b u x y) (n : ℕ) :
    satisfies a b (y (n+1)) (y n) (u (n+1)) ∧
    y (n+2) = value a b (y (n+1)) (y n) (u (n+1)) := by
  constructor
  · unfold CascadeOrder.Order.NSForgeExport.satisfies CascadeOrder.Order.NSForgeExport.value
    ring
  · rw [h.2.2.2 (n+1), h.2.2.1 (n+1), h.2.2.2 n]
    unfold CascadeOrder.Order.NSForgeExport.value
    ring

/-- Every input sequence has identical observable output when the two
    normalized stages are exchanged. The hidden intermediate may differ. -/
theorem swap {a b : ℝ} {u x y w z : ℕ → ℝ}
    (h : Chain a b u x y) (k : Chain b a u w z) : y = z := by
  have pair : ∀ n, y n = z n ∧ y (n+1) = z (n+1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h.2.1.trans k.2.1.symm, ?_⟩
      rw [h.2.2.2, k.2.2.2, h.2.2.1, k.2.2.1, h.1, k.1, h.2.1, k.2.1]
      ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [(eliminate h n).2, (eliminate k n).2, ih.1, ih.2]
      unfold CascadeOrder.Order.NSForgeExport.value
      ring
  exact funext fun n => (pair n).1

end Order
end CascadeOrder
