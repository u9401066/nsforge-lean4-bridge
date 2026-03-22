import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Experiment 019: Core Temperature Model

Formal verification of perioperative temperature regulation.
Hypothermia (T < 36°C) is a major concern during general anesthesia.
-/

structure TempParams where
  k_loss : ℝ
  T_ambient : ℝ
  Q_warming : ℝ
  Q_metabolic : ℝ
  hk : k_loss > 0
  hTa : T_ambient > 0
  hTa_lt : T_ambient < 30
  hQw : Q_warming ≥ 0
  hQm : Q_metabolic ≥ 0

noncomputable def tempRate (p : TempParams) (T : ℝ) : ℝ :=
  -(p.k_loss * (T - p.T_ambient)) + p.Q_warming + p.Q_metabolic

noncomputable def steadyStateTemp (p : TempParams) : ℝ :=
  p.T_ambient + (p.Q_warming + p.Q_metabolic) / p.k_loss

noncomputable def q10Clearance (CL Q10 T : ℝ) : ℝ :=
  CL * Q10 ^ ((T - 37) / 10)

-- Theorem 1: Steady state equilibrium characterization
theorem ss_equilibrium (p : TempParams) :
    tempRate p (steadyStateTemp p) = 0 := by
  unfold tempRate steadyStateTemp
  have hk_ne : p.k_loss ≠ 0 := ne_of_gt p.hk
  field_simp
  ring

-- Theorem 2: Temperature decreases above steady state
theorem temp_decreases_above_ss (p : TempParams) (T : ℝ)
    (hT : T > steadyStateTemp p) :
    tempRate p T < 0 := by
  have h0 := ss_equilibrium p
  unfold tempRate at *
  unfold steadyStateTemp at hT
  nlinarith [mul_pos p.hk (show T - (p.T_ambient + (p.Q_warming + p.Q_metabolic) / p.k_loss) > 0 from by linarith), div_mul_cancel₀ (p.Q_warming + p.Q_metabolic) (ne_of_gt p.hk)]

-- Theorem 3: Temperature increases below steady state
theorem temp_increases_below_ss (p : TempParams) (T : ℝ)
    (hT : T < steadyStateTemp p) :
    tempRate p T > 0 := by
  have heq := ss_equilibrium p
  -- tempRate p T - tempRate p (ss) = k * (ss - T) > 0
  have : tempRate p T - tempRate p (steadyStateTemp p) = p.k_loss * (steadyStateTemp p - T) := by
    unfold tempRate; ring
  linarith [mul_pos p.hk (show steadyStateTemp p - T > 0 from by linarith)]

-- Theorem 4: Steady state above ambient
theorem ss_above_ambient (p : TempParams) :
    steadyStateTemp p ≥ p.T_ambient := by
  unfold steadyStateTemp
  have h1 : p.Q_warming + p.Q_metabolic ≥ 0 := by linarith [p.hQw, p.hQm]
  have h2 : p.k_loss > 0 := p.hk
  linarith [div_nonneg h1 (le_of_lt h2)]

-- Theorem 5: More warming → higher steady state
theorem more_warming_higher_ss (k Ta Qm Qw₁ Qw₂ : ℝ)
    (hk : k > 0) (hQw : Qw₁ < Qw₂) :
    Ta + (Qw₁ + Qm) / k < Ta + (Qw₂ + Qm) / k := by
  have : (Qw₁ + Qm) / k < (Qw₂ + Qm) / k := div_lt_div_of_pos_right (by linarith) hk
  linarith

-- Theorem 6: No warming → hypothermia risk
theorem no_warming_hypothermia (p : TempParams)
    (hQw : p.Q_warming = 0)
    (hInsufficient : p.Q_metabolic < p.k_loss * (36 - p.T_ambient)) :
    steadyStateTemp p < 36 := by
  unfold steadyStateTemp
  rw [hQw, zero_add]
  have : p.Q_metabolic / p.k_loss < 36 - p.T_ambient := by
    exact (div_lt_iff₀ p.hk).mpr (by linarith)
  linarith

-- Theorem 7: Q10 at normothermia = baseline
theorem q10_at_normothermia (CL Q10 : ℝ) :
    q10Clearance CL Q10 37 = CL := by
  unfold q10Clearance
  simp [sub_self, zero_div, Real.rpow_zero, mul_one]

-- Theorem 8: Hypothermia decreases clearance
theorem hypothermia_decreases_clearance (CL Q10 T : ℝ)
    (hCL : CL > 0) (hQ10 : Q10 > 1) (hT : T < 37) :
    q10Clearance CL Q10 T < CL := by
  unfold q10Clearance
  have hexp_neg : (T - 37) / 10 < 0 := by linarith
  have hpow_lt : Q10 ^ ((T - 37) / 10) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hQ10 hexp_neg
  nlinarith

-- Theorem 9: Q10 clearance always positive
theorem q10_clearance_pos (CL Q10 T : ℝ)
    (hCL : CL > 0) (hQ10 : Q10 > 0) :
    q10Clearance CL Q10 T > 0 := by
  unfold q10Clearance
  exact mul_pos hCL (Real.rpow_pos_of_pos hQ10 _)

-- Theorem 10: Rate is linear in temperature (sensitivity analysis)
theorem rate_linearity (p : TempParams) (T₁ T₂ : ℝ) :
    tempRate p T₁ - tempRate p T₂ = p.k_loss * (T₂ - T₁) := by
  unfold tempRate; ring
