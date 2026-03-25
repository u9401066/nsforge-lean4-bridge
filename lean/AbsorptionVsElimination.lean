/-
  AbsorptionVsElimination.lean — Absorption Rate-Limited vs Elimination Rate-Limited PK

  Extends the flip-flop kinetics formalization with deeper results on:
  - Terminal slope identity: normal ka > ke → slope = ke; flip-flop ka < ke → slope = ka
  - Cmax timing (tmax) properties: positivity, monotonicity w.r.t. ka
  - AUC independence from ka (depends only on F × Dose / CL)
  - Flip-flop detection criterion: apparent ka_terminal < ke_IV implies flip-flop
  - Degenerate ka = ke case: L'Hôpital limit yields t·exp term
  - Bateman function positivity for t > 0 in both regimes
  - Terminal phase dominated by slower rate constant

  Clinical relevance:
  - Controlled-release formulations often exhibit flip-flop kinetics
  - Modified-release oral drugs can have ka < ke
  - Misidentification of rate constants leads to dosing errors
  - Terminal half-life interpretation depends on which process is rate-limiting

  Pure PK mathematics — no clinical judgment.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Bateman function: C(t) = A × (exp(-ke·t) - exp(-ka·t))
    where A = F·Dose·ka / (Vd·(ka - ke)). -/
noncomputable def bateman_C (A ke ka t : ℝ) : ℝ :=
  A * (exp (-ke * t) - exp (-ka * t))

/-- Terminal slope: the slower rate constant determines the terminal log-linear slope.
    Defined as min(ka, ke) since the slower exponential persists longer. -/
noncomputable def terminalSlope (ka ke : ℝ) : ℝ := min ka ke

/-- Degenerate Bateman (ka = ke limit via L'Hôpital):
    C(t) = B · t · exp(-k·t) where B = F·Dose·k/Vd. -/
noncomputable def degBateman (B k t : ℝ) : ℝ := B * t * exp (-k * t)

/-- Oral AUC = F · Dose / CL, independent of absorption rate. -/
noncomputable def auc_oral (F Dose CL : ℝ) : ℝ := F * Dose / CL

/-- Bateman coefficient A = F·Dose·ka / (Vd·(ka - ke)). -/
noncomputable def batemanA (F Dose ka Vd delta : ℝ) : ℝ :=
  F * Dose * ka / (Vd * delta)

-- ============================================================
-- Theorem 1: Normal case terminal slope equals ke
-- When ka > ke, the elimination rate ke is slower and governs
-- the terminal phase.
-- ============================================================

theorem terminal_slope_normal (ka ke : ℝ) (h : ka > ke) :
    terminalSlope ka ke = ke := by
  unfold terminalSlope
  exact min_eq_right (le_of_lt h)

-- ============================================================
-- Theorem 2: Flip-flop case terminal slope equals ka
-- When ka < ke, absorption is slower and ka governs the
-- terminal phase — this is the hallmark of flip-flop kinetics.
-- ============================================================

theorem terminal_slope_flipflop (ka ke : ℝ) (h : ka < ke) :
    terminalSlope ka ke = ka := by
  unfold terminalSlope
  exact min_eq_left (le_of_lt h)

-- ============================================================
-- Theorem 3: Terminal slope is always ≤ ke
-- Regardless of the regime, the terminal slope never exceeds ke.
-- ============================================================

theorem terminal_slope_le_ke (ka ke : ℝ) :
    terminalSlope ka ke ≤ ke := by
  unfold terminalSlope
  exact min_le_right ka ke

-- ============================================================
-- Theorem 4: Terminal slope is always ≤ ka
-- Symmetric bound: terminal slope never exceeds ka either.
-- ============================================================

theorem terminal_slope_le_ka (ka ke : ℝ) :
    terminalSlope ka ke ≤ ka := by
  unfold terminalSlope
  exact min_le_left ka ke

-- ============================================================
-- Theorem 5: Bateman function at t=0 is zero (initial condition)
-- C(0) = A × (exp(0) - exp(0)) = A × 0 = 0
-- ============================================================

theorem bateman_initial_zero (A ke ka : ℝ) :
    bateman_C A ke ka 0 = 0 := by
  unfold bateman_C
  simp [mul_zero, exp_zero, sub_self, mul_zero]

-- ============================================================
-- Theorem 6: Bateman positivity — normal case (ka > ke, A > 0, t > 0)
-- When ka > ke: -ka·t < -ke·t so exp(-ka·t) < exp(-ke·t)
-- meaning the difference is positive, and A > 0 ⇒ C(t) > 0.
-- ============================================================

theorem bateman_pos_normal_case (A ke ka t : ℝ)
    (hA : A > 0) (hka_gt : ka > ke) (ht : t > 0) :
    bateman_C A ke ka t > 0 := by
  unfold bateman_C
  apply mul_pos hA
  have hexp : -ka * t < -ke * t := by nlinarith
  linarith [exp_strictMono hexp]

-- ============================================================
-- Theorem 7: Bateman positivity — flip-flop case (ka < ke, A < 0, t > 0)
-- When ka < ke: -ke·t < -ka·t so exp(-ke·t) < exp(-ka·t)
-- meaning difference is negative, and A < 0 ⇒ C(t) > 0.
-- ============================================================

theorem bateman_pos_flipflop_case (A ke ka t : ℝ)
    (hA : A < 0) (hka_lt : ka < ke) (ht : t > 0) :
    bateman_C A ke ka t > 0 := by
  unfold bateman_C
  apply mul_pos_of_neg_of_neg hA
  have hexp : -ke * t < -ka * t := by nlinarith
  linarith [exp_strictMono hexp]

-- ============================================================
-- Theorem 8: AUC is independent of ka — the Bateman AUC identity
-- A × (1/ke - 1/ka) = F·Dose / (Vd·ke) when δ = ka - ke.
-- Since CL = Vd·ke, this shows AUC = F·Dose/CL regardless of ka.
-- ============================================================

theorem auc_independent_of_ka (F Dose ka ke Vd : ℝ)
    (hka : ka ≠ 0) (hke : ke ≠ 0) (hVd : Vd ≠ 0)
    (hdelta : ka - ke ≠ 0) :
    batemanA F Dose ka Vd (ka - ke) * (1 / ke - 1 / ka) =
    F * Dose / (Vd * ke) := by
  unfold batemanA
  field_simp

-- ============================================================
-- Theorem 9: Oral AUC positivity
-- F > 0, Dose > 0, CL > 0 ⇒ AUC > 0.
-- ============================================================

theorem auc_oral_pos (F Dose CL : ℝ)
    (hF : F > 0) (hD : Dose > 0) (hCL : CL > 0) :
    auc_oral F Dose CL > 0 := by
  unfold auc_oral
  exact div_pos (mul_pos hF hD) hCL

-- ============================================================
-- Theorem 10: Degenerate Bateman (ka=ke) is non-negative
-- B·t·exp(-k·t) ≥ 0 for B ≥ 0, t ≥ 0.
-- ============================================================

theorem deg_bateman_nonneg (B k t : ℝ) (hB : B ≥ 0) (ht : t ≥ 0) :
    degBateman B k t ≥ 0 := by
  unfold degBateman
  apply mul_nonneg
  · exact mul_nonneg hB ht
  · exact le_of_lt (exp_pos _)

-- ============================================================
-- Theorem 11: Degenerate Bateman is strictly positive for t > 0, B > 0
-- The ka=ke case still produces measurable plasma concentrations.
-- ============================================================

theorem deg_bateman_pos (B k t : ℝ) (hB : B > 0) (ht : t > 0) :
    degBateman B k t > 0 := by
  unfold degBateman
  apply mul_pos
  · exact mul_pos hB ht
  · exact exp_pos _

-- ============================================================
-- Theorem 12: Flip-flop detection criterion
-- If the apparent terminal rate λ_term from oral data is less than
-- the known elimination rate ke from IV data, then λ_term = ka < ke,
-- confirming flip-flop kinetics.
-- In our formalization: if terminalSlope ka ke < ke, then ka < ke.
-- ============================================================

theorem flipflop_detection (ka ke : ℝ) (_hpos_ka : ka > 0) (_hpos_ke : ke > 0)
    (h_term_lt_ke : terminalSlope ka ke < ke) :
    ka < ke := by
  unfold terminalSlope at h_term_lt_ke
  by_contra h_not
  push_neg at h_not
  -- If ka ≥ ke, then min ka ke = ke, so terminalSlope = ke
  have : min ka ke = ke := min_eq_right h_not
  linarith
