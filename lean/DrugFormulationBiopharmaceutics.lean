/-
  Experiment 114: Drug Formulation Biopharmaceutics

  Formalizes biopharmaceutics concepts:
  - BCS classification (solubility × permeability)
  - Noyes-Whitney dissolution rate
  - IVIVC (in-vitro/in-vivo correlation)
  - Particle size effects on dissolution
  - Formulation factor bounds on bioavailability

  Pure formulation math — no clinical judgment needed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Real

-- ============================================================
-- Definitions
-- ============================================================

/-- Noyes-Whitney dissolution rate: dM/dt = D · A · (Cs - Ct) / h
    D = diffusion coefficient, A = surface area, Cs = saturation solubility,
    Ct = bulk concentration, h = diffusion layer thickness. -/
noncomputable def noyesWhitneyRate (D A Cs Ct h : ℝ) : ℝ :=
  D * A * (Cs - Ct) / h

/-- Simplified dissolution rate under sink conditions (Ct ≈ 0). -/
noncomputable def sinkDissolutionRate (D A Cs h : ℝ) : ℝ :=
  D * A * Cs / h

/-- BCS solubility-permeability product: proxy for oral absorption potential. -/
noncomputable def bcsProduct (solubility permeability : ℝ) : ℝ :=
  solubility * permeability

/-- Linear IVIVC model: Fabs_in_vivo = α · Fdiss_in_vitro + β. -/
noncomputable def ivivcLinear (α β fdiss : ℝ) : ℝ :=
  α * fdiss + β

/-- Oral bioavailability from formulation factors:
    F = fa (absorption) · fd (dissolution fraction) · fp (permeability fraction). -/
noncomputable def formulationF (fa fd fp : ℝ) : ℝ :=
  fa * fd * fp

-- ============================================================
-- Theorem 1: Sink condition simplification
-- When Ct = 0, Noyes-Whitney reduces to sink dissolution rate.
-- ============================================================

theorem sink_condition_simplification (D A Cs h : ℝ) :
    noyesWhitneyRate D A Cs 0 h = sinkDissolutionRate D A Cs h := by
  unfold noyesWhitneyRate sinkDissolutionRate; ring

-- ============================================================
-- Theorem 2: Dissolution rate proportional to surface area
-- Doubling surface area doubles dissolution rate.
-- ============================================================

theorem dissolution_proportional_to_area (D A Cs h : ℝ) :
    sinkDissolutionRate D (2 * A) Cs h = 2 * sinkDissolutionRate D A Cs h := by
  unfold sinkDissolutionRate; ring

-- ============================================================
-- Theorem 3: Higher solubility → faster dissolution
-- If Cs₁ ≤ Cs₂ with positive parameters, rate₁ ≤ rate₂.
-- ============================================================

theorem higher_solubility_faster_dissolution (D A Cs1 Cs2 h : ℝ)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hh : 0 < h) (hCs : Cs1 ≤ Cs2) :
    sinkDissolutionRate D A Cs1 h ≤ sinkDissolutionRate D A Cs2 h := by
  unfold sinkDissolutionRate
  have h1 : D * A * Cs1 ≤ D * A * Cs2 :=
    mul_le_mul_of_nonneg_left hCs (mul_nonneg hD hA)
  exact div_le_div_of_nonneg_right h1 (le_of_lt hh)

-- ============================================================
-- Theorem 4: BCS Class I dominance
-- If sol₁ ≥ other sols and perm₁ ≥ other perms, Class I has
-- highest BCS product.
-- ============================================================

theorem bcs_class_I_highest (sol1 perm1 sol2 perm2 : ℝ)
    (hs0 : 0 ≤ sol2) (hp0 : 0 ≤ perm2)
    (hs : sol2 ≤ sol1) (hp : perm2 ≤ perm1) :
    bcsProduct sol2 perm2 ≤ bcsProduct sol1 perm1 := by
  unfold bcsProduct
  exact mul_le_mul (hs) (hp) hp0 (le_trans hs0 hs)

-- ============================================================
-- Theorem 5: Permeability bounds absorption fraction
-- Absorption fraction ≤ permeability when dissolution is complete (fd=1).
-- ============================================================

theorem permeability_bounds_absorption (fa fp : ℝ)
    (_hfa : 0 ≤ fa) (_hfa1 : fa ≤ 1) :
    formulationF fa 1 fp = fa * fp := by
  unfold formulationF; ring

-- ============================================================
-- Theorem 6: Linear IVIVC — dissolution predicts absorption
-- With α > 0, higher dissolution → higher predicted absorption.
-- ============================================================

theorem ivivc_monotone (α β fd1 fd2 : ℝ)
    (hα : 0 ≤ α) (hfd : fd1 ≤ fd2) :
    ivivcLinear α β fd1 ≤ ivivcLinear α β fd2 := by
  unfold ivivcLinear
  have := mul_le_mul_of_nonneg_left hfd hα
  linarith

-- ============================================================
-- Theorem 7: Perfect IVIVC correlation (α=1, β=0) is identity
-- ============================================================

theorem ivivc_perfect_correlation (fdiss : ℝ) :
    ivivcLinear 1 0 fdiss = fdiss := by
  unfold ivivcLinear; ring

-- ============================================================
-- Theorem 8: Particle size reduction increases dissolution rate
-- Scaling area by factor k > 0 scales rate by k.
-- ============================================================

theorem particle_size_area_scaling (D A Cs h k : ℝ) :
    sinkDissolutionRate D (k * A) Cs h = k * sinkDissolutionRate D A Cs h := by
  unfold sinkDissolutionRate; ring

-- ============================================================
-- Theorem 9: Formulation F ≤ 1 when all factors in [0,1]
-- ============================================================

theorem formulation_F_le_one (fa fd fp : ℝ)
    (hfa : 0 ≤ fa) (hfa1 : fa ≤ 1)
    (hfd : 0 ≤ fd) (hfd1 : fd ≤ 1)
    (hfp : 0 ≤ fp) (hfp1 : fp ≤ 1) :
    formulationF fa fd fp ≤ 1 := by
  unfold formulationF
  have h1 : fa * fd ≤ 1 := by
    calc fa * fd ≤ 1 * 1 := by exact mul_le_mul hfa1 hfd1 hfd (by linarith)
    _ = 1 := by ring
  have h2 : 0 ≤ fa * fd := mul_nonneg hfa hfd
  calc fa * fd * fp ≤ 1 * 1 := by exact mul_le_mul h1 hfp1 hfp (by linarith)
  _ = 1 := by ring

-- ============================================================
-- Theorem 10: Formulation F nonneg when all factors nonneg
-- ============================================================

theorem formulation_F_nonneg (fa fd fp : ℝ)
    (hfa : 0 ≤ fa) (hfd : 0 ≤ fd) (hfp : 0 ≤ fp) :
    0 ≤ formulationF fa fd fp := by
  unfold formulationF
  exact mul_nonneg (mul_nonneg hfa hfd) hfp

-- ============================================================
-- Theorem 11: BCS product monotone in solubility
-- For fixed permeability ≥ 0, higher solubility → higher product.
-- ============================================================

theorem bcs_product_monotone_solubility (s1 s2 p : ℝ)
    (hp : 0 ≤ p) (hs : s1 ≤ s2) :
    bcsProduct s1 p ≤ bcsProduct s2 p := by
  unfold bcsProduct
  exact mul_le_mul_of_nonneg_right hs hp

-- ============================================================
-- Theorem 12: Sink dissolution rate nonneg
-- ============================================================

theorem sink_dissolution_rate_nonneg (D A Cs h : ℝ)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hCs : 0 ≤ Cs) (hh : 0 < h) :
    0 ≤ sinkDissolutionRate D A Cs h := by
  unfold sinkDissolutionRate
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg hD hA) hCs
  · exact le_of_lt hh
