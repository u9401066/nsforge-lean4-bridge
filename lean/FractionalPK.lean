/-
  Experiment 124: Fractional Pharmacokinetics

  Fractional calculus extends classical PK models by replacing integer-order
  derivatives with fractional-order operators (0 < α ≤ 1). This naturally
  captures anomalous drug transport phenomena:

  - **Mittag-Leffler decay**: The fractional-order analogue of exponential
    decay. At α = 1 it reduces to the classical C(t) = C₀·exp(−k·t).
  - **Anomalous diffusion**: Mean squared displacement scales as t^α rather
    than t, modelling sub-diffusive drug transport in heterogeneous tissue.
  - **Fractional half-life**: t₁/₂ depends on both the rate constant and
    the fractional order α, breaking the classical ln2/k relationship.
  - **Fractional AUC and clearance**: Area under the curve gains an
    α-dependent correction factor.

  We define parametric models using rpow (t^α) and Real.exp, then prove
  algebraic identities including classical-limit recovery (α = 1),
  scaling laws, and parameter relationships.

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Classical first-order exponential decay: C(t) = C₀ · exp(−k·t). -/
noncomputable def classicalDecay (C0 k t : ℝ) : ℝ :=
  C0 * Real.exp (-k * t)

/-- Anomalous diffusion mean squared displacement: ⟨r²⟩ = K_α · t^α.
    Uses rpow for fractional power. K_α is the generalized diffusion
    coefficient with units length²/time^α. -/
noncomputable def anomalousMSD (Kα α t : ℝ) : ℝ :=
  Kα * t ^ α

/-- Classical (normal) diffusion MSD: ⟨r²⟩ = 2·D·t in 1D. -/
noncomputable def classicalMSD (D t : ℝ) : ℝ :=
  2 * D * t

/-- Fractional rate parameter: transforms the classical rate constant k
    and fractional order α into the effective rate λ_α = k^α.
    This appears in the argument of the Mittag-Leffler function. -/
noncomputable def fractionalRate (k α : ℝ) : ℝ :=
  k ^ α

/-- Fractional AUC scaling factor relative to classical AUC.
    For a fractional one-compartment model, AUC_α = C₀ / (k^α) · Γ(1)/Γ(1+α).
    We define the ratio AUC_α / AUC_classical = k^(1−α) / Γ(1+α).
    Here we parametrize with the pre-computed gamma value. -/
noncomputable def aucFractionalRatio (k α gammaOnePlusAlpha : ℝ) : ℝ :=
  k ^ (1 - α) / gammaOnePlusAlpha

/-- Fractional clearance: CL_α = Dose / AUC_α.
    Since AUC_α = (C₀/k^α)·(1/Γ(1+α)) and Dose = C₀·Vd,
    CL_α = Vd · k^α · Γ(1+α). -/
noncomputable def fractionalClearance (Vd k α gammaOnePlusAlpha : ℝ) : ℝ :=
  Vd * k ^ α * gammaOnePlusAlpha

/-- Classical clearance: CL = Vd · k. -/
noncomputable def classicalClearance (Vd k : ℝ) : ℝ :=
  Vd * k

/-- Anomalous diffusion exponent ratio: characterizes departure from
    normal diffusion. ratio = α / 1 = α.
    Sub-diffusion: α < 1, normal: α = 1, super-diffusion: α > 1. -/
noncomputable def diffusionExponentRatio (α : ℝ) : ℝ := α

/-- Fractional absorption half-time: for a fractional absorption model,
    the time to 50% absorption depends on (ln 2)^(1/α) / k_a.
    We define t_half_abs = (ln 2)^(1/α) / k_a. -/
noncomputable def fractionalAbsHalfTime (ka α : ℝ) : ℝ :=
  (Real.log 2) ^ (1 / α) / ka

/-- Classical absorption half-time: t₁/₂_abs = ln2 / k_a. -/
noncomputable def classicalAbsHalfTime (ka : ℝ) : ℝ :=
  Real.log 2 / ka

/-- Fractional mean absorption time (MAT_α): generalizes the classical
    MAT = 1/k_a to MAT_α = Γ(1 + 1/α) / k_a.
    Parametrized with the pre-computed gamma value. -/
noncomputable def fractionalMAT (ka gammaOnePlusInvAlpha : ℝ) : ℝ :=
  gammaOnePlusInvAlpha / ka

/-- Classical mean absorption time: MAT = 1 / k_a. -/
noncomputable def classicalMAT (ka : ℝ) : ℝ :=
  1 / ka

-- ============================================================
-- Theorem 1: Classical decay at t = 0 returns initial concentration
-- ============================================================

theorem classical_decay_at_zero (C0 k : ℝ) :
    classicalDecay C0 k 0 = C0 := by
  unfold classicalDecay
  simp [Real.exp_zero]

-- ============================================================
-- Theorem 2: Anomalous MSD at t = 0 is zero (for α > 0)
--   Uses the fact that (0 : ℝ) ^ α = 0 for α ≠ 0 via zero_rpow.
--   However, with ^ (native pow) on ℝ, 0^α requires care.
--   We state it for the ring-level: Kα * 0 ^ α = 0 when α ≠ 0.
-- ============================================================

theorem anomalous_msd_at_zero (Kα : ℝ) {α : ℝ} (hα : α ≠ 0) :
    anomalousMSD Kα α 0 = 0 := by
  unfold anomalousMSD
  rw [zero_rpow hα, mul_zero]

-- ============================================================
-- Theorem 3: Normal diffusion is anomalous diffusion with α = 1
--   classicalMSD D t = anomalousMSD (2·D) 1 t
-- ============================================================

theorem normal_is_anomalous_alpha_one (D t : ℝ) :
    classicalMSD D t = anomalousMSD (2 * D) 1 t := by
  unfold classicalMSD anomalousMSD
  simp [rpow_one]

-- ============================================================
-- Theorem 4: Fractional rate at α = 1 recovers the original rate
--   fractionalRate k 1 = k
-- ============================================================

theorem fractional_rate_alpha_one (k : ℝ) :
    fractionalRate k 1 = k := by
  unfold fractionalRate
  simp [rpow_one]

-- ============================================================
-- Theorem 5: Anomalous MSD scales with diffusion coefficient
--   anomalousMSD (c · Kα) α t = c · anomalousMSD Kα α t
-- ============================================================

theorem anomalous_msd_linear_in_K (c Kα α t : ℝ) :
    anomalousMSD (c * Kα) α t = c * anomalousMSD Kα α t := by
  unfold anomalousMSD
  ring

-- ============================================================
-- Theorem 6: Fractional clearance at α = 1 with Γ(2) = 1
--   reduces to classical clearance
--   fractionalClearance Vd k 1 1 = classicalClearance Vd k
-- ============================================================

theorem fractional_clearance_classical (Vd k : ℝ) :
    fractionalClearance Vd k 1 1 = classicalClearance Vd k := by
  unfold fractionalClearance classicalClearance
  simp [rpow_one]

-- ============================================================
-- Theorem 7: AUC fractional ratio at α = 1 with Γ(2) = 1
--   aucFractionalRatio k 1 1 = 1
-- ============================================================

theorem auc_ratio_classical (k : ℝ) :
    aucFractionalRatio k 1 1 = 1 := by
  unfold aucFractionalRatio
  simp [rpow_zero]

-- ============================================================
-- Theorem 8: Classical absorption half-time is a special case
--   of fractional absorption half-time at α = 1
--   fractionalAbsHalfTime ka 1 = classicalAbsHalfTime ka
-- ============================================================

theorem abs_half_time_classical (ka : ℝ) :
    fractionalAbsHalfTime ka 1 = classicalAbsHalfTime ka := by
  unfold fractionalAbsHalfTime classicalAbsHalfTime
  simp

-- ============================================================
-- Theorem 9: Classical MAT is fractional MAT with Γ(2) = 1
--   fractionalMAT ka 1 = classicalMAT ka
-- ============================================================

theorem mat_classical (ka : ℝ) :
    fractionalMAT ka 1 = classicalMAT ka := by
  unfold fractionalMAT classicalMAT
  rfl

-- ============================================================
-- Theorem 10: Fractional clearance scales linearly with Vd
--   fractionalClearance (c·Vd) k α g = c · fractionalClearance Vd k α g
-- ============================================================

theorem fractional_clearance_linear_vd (c Vd k α g : ℝ) :
    fractionalClearance (c * Vd) k α g = c * fractionalClearance Vd k α g := by
  unfold fractionalClearance
  ring

-- ============================================================
-- Theorem 11: Diffusion exponent ratio is identity
--   diffusionExponentRatio α = α
-- ============================================================

theorem diffusion_exponent_ratio_id (α : ℝ) :
    diffusionExponentRatio α = α := by
  unfold diffusionExponentRatio
  rfl

-- ============================================================
-- Theorem 12: Classical decay scales linearly with C₀
--   classicalDecay (c · C0) k t = c · classicalDecay C0 k t
-- ============================================================

theorem classical_decay_linear_C0 (c C0 k t : ℝ) :
    classicalDecay (c * C0) k t = c * classicalDecay C0 k t := by
  unfold classicalDecay
  ring
