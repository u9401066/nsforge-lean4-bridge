/-
  Experiment 062: Biophase & Hysteresis Loop Mathematics

  Formalizes the concentration-effect hysteresis:
  - Counter-clockwise hysteresis: effect lags behind plasma concentration
  - Collapsing hysteresis by plotting effect vs Ce instead of Cp
  - Effect compartment as first-order filter (ke0 link model)
  - Proteresis (clockwise) vs hysteresis (counter-clockwise)

  Mathematical basis for understanding PK-PD temporal disconnect.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- First-order filter: output follows input with lag.
    y(t) = x_ss × (1 - exp(-k×t)) when input is step to x_ss. -/
noncomputable def firstOrderFilter (xss k t : ℝ) : ℝ :=
  xss * (1 - exp (-k * t))

/-- Emax model: E = Emax × C^γ / (EC50^γ + C^γ).
    Using natural number exponent γ for simplicity. -/
noncomputable def emaxEffect (emax ec50 : ℝ) (γ : ℕ) (c : ℝ) : ℝ :=
  emax * c ^ γ / (ec50 ^ γ + c ^ γ)

/-- Hysteresis magnitude: difference between effect at same Cp
    during rising vs falling phase. Measured as |E_rise - E_fall|. -/
noncomputable def hysteresisMagnitude (e_rise e_fall : ℝ) : ℝ :=
  |e_rise - e_fall|

/-- Link model lag: Ce tracks Cp with rate ke0. -/
noncomputable def ceFromCpStep (cpss ke0 t : ℝ) : ℝ :=
  cpss * (1 - exp (-ke0 * t))

-- ============================================================
-- Theorem 1: Filter output starts at zero
-- ============================================================

theorem filter_zero_at_start (xss k : ℝ) :
    firstOrderFilter xss k 0 = 0 := by
  unfold firstOrderFilter; simp [exp_zero]

-- ============================================================
-- Theorem 2: Filter output approaches steady state
-- ============================================================

theorem filter_lt_ss (xss k t : ℝ) (hxss : xss > 0) (_hk : k > 0) (_ht : t > 0) :
    firstOrderFilter xss k t < xss := by
  unfold firstOrderFilter
  have : exp (-k * t) > 0 := exp_pos _
  nlinarith

-- ============================================================
-- Theorem 3: Filter is monotonically increasing
-- ============================================================

theorem filter_monotone (xss k t₁ t₂ : ℝ) (hxss : xss > 0) (hk : k > 0)
    (ht : t₁ < t₂) :
    firstOrderFilter xss k t₁ < firstOrderFilter xss k t₂ := by
  unfold firstOrderFilter
  apply mul_lt_mul_of_pos_left _ hxss
  have : exp (-k * t₂) < exp (-k * t₁) := by
    apply exp_lt_exp.mpr; nlinarith
  linarith

-- ============================================================
-- Theorem 4: Hysteresis is zero when effects are equal
-- ============================================================

theorem no_hysteresis_at_equilibrium (e : ℝ) :
    hysteresisMagnitude e e = 0 := by
  unfold hysteresisMagnitude; simp

-- ============================================================
-- Theorem 5: Hysteresis is symmetric
-- ============================================================

theorem hysteresis_symmetric (e₁ e₂ : ℝ) :
    hysteresisMagnitude e₁ e₂ = hysteresisMagnitude e₂ e₁ := by
  unfold hysteresisMagnitude; exact abs_sub_comm e₁ e₂

-- ============================================================
-- Theorem 6: Hysteresis non-negative
-- ============================================================

theorem hysteresis_nonneg (e₁ e₂ : ℝ) :
    hysteresisMagnitude e₁ e₂ ≥ 0 := by
  unfold hysteresisMagnitude; exact abs_nonneg _

-- ============================================================
-- Theorem 7: Emax effect is zero at zero concentration
-- ============================================================

theorem emax_zero_at_zero (emax ec50 : ℝ) (γ : ℕ) (hγ : γ ≥ 1) :
    emaxEffect emax ec50 γ 0 = 0 := by
  unfold emaxEffect; simp [zero_pow (by omega : γ ≠ 0)]

-- ============================================================
-- Theorem 8: Ce from step tracks Cp step (same as filter)
-- ============================================================

theorem ce_is_filter (cpss ke0 t : ℝ) :
    ceFromCpStep cpss ke0 t = firstOrderFilter cpss ke0 t := rfl

-- ============================================================
-- Theorem 9: Higher ke0 collapses hysteresis faster
-- ============================================================

theorem higher_ke0_less_lag (cpss ke0₁ ke0₂ t : ℝ) (hcpss : cpss > 0)
    (_hke0₁ : ke0₁ > 0) (hke0₂ : ke0₂ > ke0₁) (ht : t > 0) :
    ceFromCpStep cpss ke0₁ t < ceFromCpStep cpss ke0₂ t := by
  unfold ceFromCpStep
  apply mul_lt_mul_of_pos_left _ hcpss
  have : exp (-ke0₂ * t) < exp (-ke0₁ * t) := by
    apply exp_lt_exp.mpr; nlinarith
  linarith

-- ============================================================
-- Theorem 10: Filter output non-negative
-- ============================================================

theorem filter_nonneg (xss k t : ℝ) (hxss : xss ≥ 0) (hk : k > 0) (ht : t ≥ 0) :
    firstOrderFilter xss k t ≥ 0 := by
  unfold firstOrderFilter
  apply mul_nonneg hxss
  have : exp (-k * t) ≤ 1 := by
    calc exp (-k * t) ≤ exp 0 := exp_le_exp_of_le (by nlinarith)
      _ = 1 := exp_zero
  linarith

-- ============================================================
-- Theorem 11: Triangle inequality for hysteresis
-- ============================================================

theorem hysteresis_triangle (e₁ e₂ e₃ : ℝ) :
    hysteresisMagnitude e₁ e₃ ≤ hysteresisMagnitude e₁ e₂ + hysteresisMagnitude e₂ e₃ := by
  unfold hysteresisMagnitude
  calc |e₁ - e₃| = |(e₁ - e₂) + (e₂ - e₃)| := by ring_nf
    _ ≤ |e₁ - e₂| + |e₂ - e₃| := abs_add_le _ _

-- ============================================================
-- Theorem 12: Zero step → zero Ce
-- ============================================================

theorem zero_step_zero_ce (ke0 t : ℝ) :
    ceFromCpStep 0 ke0 t = 0 := by
  unfold ceFromCpStep; ring


/- A separate timing model. Both limbs are linear in the same normalized input.
   The real-valued contrast and the binary sampling experiment have different data.
   No compartment, biological state, or error distribution is inferred here. -/
namespace ObservationLag

/- Reviewed NSForge export. Arguments in order: downwait, observed, speed, upwait.
   See docs/physiology/134.md for the fixed code, model digest and mapping. -/
namespace NSForgeExport
noncomputable def value (x0 x1 x2 x3 : ℝ) : ℝ := (((((0 : ℝ) - x0) * x2) + x1) - (x2 * x3))
def admissible (x0 _x1 x2 x3 : ℝ) : Prop := (x2 > (0 : ℝ)) ∧ (x3 ≥ (0 : ℝ)) ∧ (x0 ≥ (0 : ℝ))
def satisfies (x0 x1 x2 x3 : ℝ) : Prop := (x1 = (((value x0 x1 x2 x3) + (x2 * x3)) + (x2 * x0)))
end NSForgeExport

open NSForgeExport

/-- Substitution with explicitly measured waits. Does not infer those waits. -/
theorem solvesContrast (downwait observed speed upwait : ℝ)
    (_h : admissible downwait observed speed upwait) :
    satisfies downwait observed speed upwait := by
  unfold satisfies value
  ring

/-- Two exact contrasts with a common total wait. Rates and signs are known. -/
theorem recoverShared (a b fast slow gap wait : ℝ) (hab : a ≠ b)
    (hf : fast = gap + a * wait) (hs : slow = gap + b * wait) :
    gap = (a * slow - b * fast) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab), hf, hs]
  ring

/-- Without the shared-wait premise, a nonnegative gap can be hidden entirely
    by separate nonnegative waits at every strictly positive rate. -/
theorem variableWait (gap : ℝ) (hg : 0 ≤ gap) :
    ∀ rate : ℝ, 0 < rate → ∃ wait : ℝ, 0 ≤ wait ∧ gap = rate * wait := by
  intro rate hr
  exact ⟨gap / rate, div_nonneg hg hr.le, (mul_div_cancel₀ gap hr.ne').symm⟩

/-- At a 2:1 speed ratio, wait drift is measured in units of the fast rate
    times total waiting time. Errors are absolute bounds, not standard errors. -/
theorem contrastError (fast slow gap w₁ w₂ e₁ e₂ drift : ℝ)
    (hf : |fast - (gap + w₁)| ≤ e₁) (hs : |slow - (gap + w₂/2)| ≤ e₂)
    (hw : |w₂ - w₁| ≤ drift) :
    |(2*slow - fast) - gap| ≤ 2*e₂ + e₁ + drift := by
  rw [abs_le] at hf hs hw ⊢
  constructor <;> linarith

/-- A low-input response on a triangle of limb length R, translated by k.
    At equality on either limb it is absent. -/
def responds (R k t : ℝ) : Prop := t < R/2 + k ∨ 3*R/2 + k < t

/-- Moving the two normalized thresholds apart by h on each side produces
    the same binary trace as delaying a fixed threshold by R*h seconds. -/
theorem sameTrace (R h t : ℝ) (hR : 0 < R) :
    (t/R < 1/2+h ∨ (2*R-t)/R < 1/2-h) ↔ responds R (R*h) t := by
  rw [responds, div_lt_iff₀ hR, div_lt_iff₀ hR]
  constructor <;> rintro (h₁ | h₂)
  · left; nlinarith
  · right; nlinarith
  · left; nlinarith
  · right; nlinarith

/-- One real centre c is robust when ALL admissible query times give
    disjoint outputs. Compare the two possible times independently. -/
def separates (R a b e c : ℝ) : Prop :=
  0 ≤ c-e ∧ c+e ≤ 2*R ∧
    ∀ u ∈ Set.Icc (c-e) (c+e), ∀ v ∈ Set.Icc (c-e) (c+e),
      (responds R a u ↔ ¬ responds R b v)

/-- Touching at equality is ambiguous. The midpoint witnesses sufficiency
    for a real centre. Integer schedules still require a grid check. -/
theorem separatesIff (R a b e : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ R/2) (he : 0 ≤ e) :
    (∃ c, separates R a b e c) ↔ 2*e < b-a := by
  constructor
  · rintro ⟨c, _, _, different⟩
    by_contra! close
    have h := different (c-e) ⟨le_rfl, by linarith⟩
      (c-e+(b-a)) ⟨by linarith, by linarith⟩
    have same : responds R a (c-e) ↔ responds R b (c-e+(b-a)) := by
      unfold responds
      exact or_congr ⟨fun _ => by linarith, fun _ => by linarith⟩
        ⟨fun _ => by linarith, fun _ => by linarith⟩
    exact iff_not_self (same.symm.trans h)
  · intro far
    refine ⟨R/2+(a+b)/2, by linarith, by linarith, ?_⟩
    rintro u ⟨ulo, uhi⟩ v ⟨vlo, vhi⟩
    have yes : responds R b v := Or.inl (by linarith)
    have no : ¬ responds R a u := by
      rintro (early | late) <;> linarith
    exact iff_of_false no (not_not_intro yes)

end ObservationLag
