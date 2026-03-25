import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Experiment 108: Perioperative Pharmacokinetic Changes

Formal verification of PK parameter changes during surgery:
- Blood loss dilution effect on drug concentration
- Fluid resuscitation expanding Vd
- Hypothermia-induced clearance reduction (Q10 rule)
- Cardiopulmonary bypass (CPB) hemodilution & sequestration
- Combined effects on half-life
- Post-CPB concentration rebound

## Clinical Context
During major surgery (especially cardiac surgery with CPB), drug PK parameters
change dramatically. Blood loss and fluid replacement dilute plasma drug
concentration. Hypothermia (intentional or unintentional) reduces hepatic
clearance via the Q10 rule. CPB further complicates things: prime volume
causes acute hemodilution, circuit sequestration reduces available drug,
and rewarming/separation from bypass causes concentration rebound.

Understanding these changes is critical for correct intraoperative dosing.
-/

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Drug concentration = amount / volume of distribution -/
noncomputable def drugConc (amount Vd : ℝ) : ℝ := amount / Vd

/-- Concentration after dilution: same amount in larger volume -/
noncomputable def dilutedConc (amount V_original V_added : ℝ) : ℝ :=
  amount / (V_original + V_added)

/-- Effective Vd after fluid bolus -/
noncomputable def expandedVd (Vd_base V_fluid alpha : ℝ) : ℝ :=
  Vd_base + alpha * V_fluid

/-- Q10 clearance adjustment for temperature -/
noncomputable def q10CL (CL_base Q10 T : ℝ) : ℝ :=
  CL_base * Q10 ^ ((T - 37) / 10)

/-- Concentration after CPB prime dilution -/
noncomputable def cpbDilutedConc (amount V_blood V_prime : ℝ) : ℝ :=
  amount / (V_blood + V_prime)

/-- Proportional half-life (∝ Vd / CL, omitting ln2 constant) -/
noncomputable def propHalfLife (Vd CL : ℝ) : ℝ := Vd / CL

/-- Post-CPB concentration after prime volume removal -/
noncomputable def postCPBConc (amount V_total V_removed : ℝ) : ℝ :=
  amount / (V_total - V_removed)

-- ============================================================
-- Theorem 1: Dilution reduces concentration
-- Adding fluid volume to a fixed drug amount lowers concentration.
-- ============================================================

theorem dilution_reduces_conc (amount V V_added : ℝ)
    (hA : amount > 0) (hV : V > 0) (hVa : V_added > 0) :
    dilutedConc amount V V_added < drugConc amount V := by
  unfold dilutedConc drugConc
  have h1 : V > 0 := hV
  have h2 : V + V_added > 0 := by linarith
  have h3 : V < V + V_added := by linarith
  exact div_lt_div_of_pos_left hA h1 h3

-- ============================================================
-- Theorem 2: Dilution is proportional
-- C_new / C_old = V_old / (V_old + V_added)
-- Equivalently: C_new * (V_old + V_added) = C_old * V_old
-- ============================================================

theorem dilution_proportional (amount V V_added : ℝ)
    (hV : V > 0) (hVa : V_added ≥ 0) :
    dilutedConc amount V V_added * (V + V_added) = drugConc amount V * V := by
  unfold dilutedConc drugConc
  have h1 : V ≠ 0 := ne_of_gt hV
  have h2 : V + V_added ≠ 0 := ne_of_gt (by linarith : V + V_added > 0)
  field_simp

-- ============================================================
-- Theorem 3: Fluid bolus increases Vd
-- ============================================================

theorem fluid_bolus_increases_vd (Vd_base V_fluid alpha : ℝ)
    (hVf : V_fluid > 0) (hα : alpha > 0) :
    expandedVd Vd_base V_fluid alpha > Vd_base := by
  unfold expandedVd
  linarith [mul_pos hα hVf]

-- ============================================================
-- Theorem 4: Larger Vd → lower concentration (same amount)
-- ============================================================

theorem larger_vd_lower_conc (amount Vd₁ Vd₂ : ℝ)
    (hA : amount > 0) (hV1 : Vd₁ > 0) (hV2 : Vd₁ < Vd₂) :
    drugConc amount Vd₂ < drugConc amount Vd₁ := by
  unfold drugConc
  exact div_lt_div_of_pos_left hA hV1 hV2

-- ============================================================
-- Theorem 5: Q10 at normothermia = baseline clearance
-- ============================================================

theorem q10_normothermia (CL Q10 : ℝ) :
    q10CL CL Q10 37 = CL := by
  unfold q10CL
  simp [sub_self, zero_div, Real.rpow_zero, mul_one]

-- ============================================================
-- Theorem 6: Hypothermia reduces clearance (Q10 > 1, T < 37)
-- ============================================================

theorem hypothermia_reduces_cl (CL Q10 T : ℝ)
    (hCL : CL > 0) (hQ : Q10 > 1) (hT : T < 37) :
    q10CL CL Q10 T < CL := by
  unfold q10CL
  have hexp_neg : (T - 37) / 10 < 0 := by linarith
  have hpow_lt : Q10 ^ ((T - 37) / 10) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hQ hexp_neg
  nlinarith

-- ============================================================
-- Theorem 7: Q10 clearance always positive
-- ============================================================

theorem q10_cl_pos (CL Q10 T : ℝ)
    (hCL : CL > 0) (hQ : Q10 > 0) :
    q10CL CL Q10 T > 0 := by
  unfold q10CL
  exact mul_pos hCL (Real.rpow_pos_of_pos hQ _)

-- ============================================================
-- Theorem 8: CPB prime volume dilutes concentration
-- ============================================================

theorem cpb_prime_dilutes (amount V_blood V_prime : ℝ)
    (hA : amount > 0) (hVb : V_blood > 0) (hVp : V_prime > 0) :
    cpbDilutedConc amount V_blood V_prime < drugConc amount V_blood := by
  unfold cpbDilutedConc drugConc
  exact div_lt_div_of_pos_left hA hVb (by linarith)

-- ============================================================
-- Theorem 9: Decreased CL increases half-life (Vd fixed)
-- ============================================================

theorem decreased_cl_increases_halflife (Vd CL₁ CL₂ : ℝ)
    (hVd : Vd > 0) (_ : CL₁ > 0) (hCL2 : CL₂ > 0)
    (hCL : CL₂ < CL₁) :
    propHalfLife Vd CL₁ < propHalfLife Vd CL₂ := by
  unfold propHalfLife
  exact div_lt_div_of_pos_left hVd hCL2 hCL

-- ============================================================
-- Theorem 10: Increased Vd increases half-life (CL fixed)
-- ============================================================

theorem increased_vd_increases_halflife (Vd₁ Vd₂ CL : ℝ)
    (hCL : CL > 0) (hVd : Vd₁ < Vd₂) :
    propHalfLife Vd₁ CL < propHalfLife Vd₂ CL := by
  unfold propHalfLife
  exact div_lt_div_of_pos_right hVd hCL

-- ============================================================
-- Theorem 11: Combined effect — hypothermia + Vd expansion
-- both increase half-life
-- ============================================================

theorem combined_halflife_increase (Vd₁ Vd₂ CL₁ CL₂ : ℝ)
    (_ : Vd₁ > 0) (_ : Vd₂ > 0) (_ : CL₁ > 0) (hCL2 : CL₂ > 0)
    (hVd : Vd₁ < Vd₂) (hCL : CL₂ < CL₁) :
    propHalfLife Vd₁ CL₁ < propHalfLife Vd₂ CL₂ := by
  unfold propHalfLife
  calc Vd₁ / CL₁ < Vd₂ / CL₁ := by
        apply div_lt_div_of_pos_right hVd; linarith
    _ ≤ Vd₂ / CL₂ := by
        apply div_le_div_of_nonneg_left (le_of_lt (by linarith : (0 : ℝ) < Vd₂)) hCL2
        exact le_of_lt hCL

-- ============================================================
-- Theorem 12: Post-CPB rebound — removing prime volume
-- increases concentration
-- ============================================================

theorem post_cpb_rebound (amount V_total V_removed : ℝ)
    (hA : amount > 0) (_ : V_total > 0)
    (hVr : V_removed > 0) (hVr_lt : V_removed < V_total) :
    drugConc amount V_total < postCPBConc amount V_total V_removed := by
  unfold drugConc postCPBConc
  have h1 : V_total - V_removed > 0 := by linarith
  have h2 : V_total - V_removed < V_total := by linarith
  exact div_lt_div_of_pos_left hA h1 h2
