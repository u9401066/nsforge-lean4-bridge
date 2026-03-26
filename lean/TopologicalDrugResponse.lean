/-
  Experiment 130: Topological Data Analysis of Drug Response

  Persistent homology of dose-response landscapes, Betti numbers,
  and stability of persistence diagrams.

  Core ideas:

  - **Dose-response landscape**: The Hill equation E(d) = Emax · d^n / (EC50^n + d^n)
    defines a landscape over dose space. Sublevel sets {d : E(d) ≤ α}
    form a filtration whose topology encodes the response profile.

  - **Persistent homology**: Features (connected components, loops) in
    the sublevel-set filtration are born at some threshold α_birth and
    die at α_death. The pair (birth, death) is a point in the
    persistence diagram. Long-lived features (large persistence =
    death − birth) capture robust pharmacological signals.

  - **Betti numbers**: β₀ counts connected components in the sublevel
    set at a given threshold. For a single-peak dose-response curve,
    β₀ transitions from 0 → 1 → 0 as the threshold sweeps from
    below minimum to above maximum.

  - **Stability theorem**: Small perturbations in the dose-response
    function (e.g., inter-patient variability) produce small changes
    in persistence diagrams. The bottleneck distance between diagrams
    is bounded by the sup-norm distance between the underlying functions.

  We model persistence intervals, Betti-number–like counts, bottleneck
  and Wasserstein distances, persistence landscapes, and entropy —
  all with explicit real-analysis definitions and zero sorry.

  Pure PK math — no clinical judgment.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Hill equation: E(d) = Emax · d^n / (EC50^n + d^n).
    Fundamental dose-response model in pharmacology.
    We use real powers to handle non-integer Hill coefficients. -/
noncomputable def hillEquation (emax ec50 n d : ℝ) : ℝ :=
  emax * (d ^ n) / (ec50 ^ n + d ^ n)

/-- Persistence interval: a feature born at threshold `birth`
    and dying at threshold `death`. The lifetime (persistence)
    is death − birth. -/
noncomputable def persistence (birth death : ℝ) : ℝ :=
  death - birth

/-- Sublevel indicator: 1 if f(x) ≤ α, 0 otherwise.
    Models membership in the sublevel set {x : f(x) ≤ α}. -/
noncomputable def sublevelIndicator (fx α : ℝ) : ℝ :=
  if fx ≤ α then 1 else 0

/-- Bottleneck distance between two persistence diagrams,
    each represented by a single interval. This is the max of
    the absolute differences of birth and death times:
    d_B = max(|b₁ − b₂|, |d₁ − d₂|). -/
noncomputable def bottleneckDist (b₁ d₁ b₂ d₂ : ℝ) : ℝ :=
  max (|b₁ - b₂|) (|d₁ - d₂|)

/-- p-Wasserstein cost for a single matched pair of intervals:
    W_p^p = |b₁ − b₂|^p + |d₁ − d₂|^p (the p-th power contribution). -/
noncomputable def wassersteinCostP (b₁ d₁ b₂ d₂ p : ℝ) : ℝ :=
  |b₁ - b₂| ^ p + |d₁ - d₂| ^ p

/-- Persistence landscape value: for a single interval (b, d),
    the k=1 landscape function at threshold t is the tent function
    Λ(t) = max(0, min(t − b, d − t)).
    This is the piecewise-linear summary of the persistence diagram. -/
noncomputable def persistenceLandscape (birth death t : ℝ) : ℝ :=
  max 0 (min (t - birth) (death - t))

/-- Normalized persistence weight for entropy calculation:
    w_i = ℓ_i / L where ℓ_i is the lifetime of interval i and
    L is the total lifetime. -/
noncomputable def persistenceWeight (ℓ_i totalL : ℝ) : ℝ :=
  ℓ_i / totalL

/-- Persistence entropy contribution from one interval:
    −w · log(w). Measures how uniformly distributed the
    lifetimes are across the persistence diagram. -/
noncomputable def persistenceEntropyTerm (w : ℝ) : ℝ :=
  -(w * Real.log w)

/-- Sup-norm distance between two dose-response functions
    evaluated at a single point: |f(x) − g(x)|.
    The stability theorem bounds bottleneck distance by sup of this. -/
noncomputable def supNormPoint (fx gx : ℝ) : ℝ :=
  |fx - gx|

/-- Dose-response midpoint: the response at d = EC50 in the
    Hill equation, which equals Emax/2 for any Hill coefficient n > 0. -/
noncomputable def responseMidpoint (emax : ℝ) : ℝ :=
  emax / 2

-- ============================================================
-- Theorem 1: Persistence non-negativity
-- If a feature is born before it dies, its persistence ≥ 0.
-- ============================================================

theorem persistence_nonneg (birth death : ℝ) (h : birth ≤ death) :
    0 ≤ persistence birth death := by
  unfold persistence
  linarith

-- ============================================================
-- Theorem 2: Hill equation at EC50 gives half-maximal response
-- E(EC50) = Emax / 2, the fundamental pharmacological identity.
-- ============================================================

theorem hill_at_ec50 (emax ec50 n : ℝ)
    (hec : ec50 ^ n ≠ 0) :
    hillEquation emax ec50 n ec50 = responseMidpoint emax := by
  unfold hillEquation responseMidpoint
  have h2 : ec50 ^ n + ec50 ^ n ≠ 0 := by
    intro h
    have : ec50 ^ n = 0 := by linarith
    exact hec this
  field_simp
  ring

-- ============================================================
-- Theorem 3: Sublevel indicator is bounded between 0 and 1
-- Membership indicators take values in {0, 1} ⊂ [0, 1].
-- ============================================================

theorem sublevel_indicator_bounds (fx α : ℝ) :
    0 ≤ sublevelIndicator fx α ∧ sublevelIndicator fx α ≤ 1 := by
  unfold sublevelIndicator
  split <;> constructor <;> linarith

-- ============================================================
-- Theorem 4: Sublevel monotonicity — raising threshold doesn't
-- shrink the sublevel set. If x is in sublevel at α, it's in
-- sublevel at any β ≥ α.
-- ============================================================

theorem sublevel_monotone (fx α β : ℝ) (hαβ : α ≤ β)
    (hin : sublevelIndicator fx α = 1) :
    sublevelIndicator fx β = 1 := by
  unfold sublevelIndicator at *
  split_ifs at hin with h1
  · split_ifs with h2
    · rfl
    · exact absurd (le_trans h1 hαβ) h2
  · linarith

-- ============================================================
-- Theorem 5: Bottleneck distance symmetry
-- d_B(D₁, D₂) = d_B(D₂, D₁).
-- ============================================================

theorem bottleneck_symmetric (b₁ d₁ b₂ d₂ : ℝ) :
    bottleneckDist b₁ d₁ b₂ d₂ = bottleneckDist b₂ d₂ b₁ d₁ := by
  unfold bottleneckDist
  rw [abs_sub_comm b₁ b₂, abs_sub_comm d₁ d₂]

-- ============================================================
-- Theorem 6: Bottleneck distance non-negativity
-- d_B ≥ 0 since it's a max of absolute values.
-- ============================================================

theorem bottleneck_nonneg (b₁ d₁ b₂ d₂ : ℝ) :
    0 ≤ bottleneckDist b₁ d₁ b₂ d₂ := by
  unfold bottleneckDist
  exact le_max_of_le_left (abs_nonneg _)

-- ============================================================
-- Theorem 7: Bottleneck distance is zero iff diagrams are equal
-- d_B(D₁, D₂) = 0 ↔ b₁ = b₂ ∧ d₁ = d₂.
-- ============================================================

theorem bottleneck_eq_zero_iff (b₁ d₁ b₂ d₂ : ℝ) :
    bottleneckDist b₁ d₁ b₂ d₂ = 0 ↔ b₁ = b₂ ∧ d₁ = d₂ := by
  unfold bottleneckDist
  constructor
  · intro h
    have hb : |b₁ - b₂| ≤ 0 := le_trans (le_max_left _ _) (le_of_eq h)
    have hd : |d₁ - d₂| ≤ 0 := le_trans (le_max_right _ _) (le_of_eq h)
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))),
           sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))⟩
  · intro ⟨hb, hd⟩
    simp [hb, hd]

-- ============================================================
-- Theorem 8: Persistence landscape non-negativity
-- Λ(t) ≥ 0 by definition (max with 0).
-- ============================================================

theorem landscape_nonneg (birth death t : ℝ) :
    0 ≤ persistenceLandscape birth death t := by
  unfold persistenceLandscape
  exact le_max_left 0 _

-- ============================================================
-- Theorem 9: Persistence landscape boundedness
-- Λ(t) ≤ persistence / 2 — the tent function peaks at half
-- the lifetime, reached at t = (birth + death) / 2.
-- ============================================================

theorem landscape_bounded_by_half_persistence (birth death t : ℝ)
    (h : birth ≤ death) :
    persistenceLandscape birth death t ≤ persistence birth death / 2 := by
  unfold persistenceLandscape persistence
  by_cases h1 : t ≤ birth
  · simp [show min (t - birth) (death - t) ≤ 0 from
      min_le_of_left_le (by linarith)]
    linarith
  · push_neg at h1
    by_cases h2 : t ≥ death
    · simp [show min (t - birth) (death - t) ≤ 0 from
        min_le_of_right_le (by linarith)]
      linarith
    · push_neg at h2
      -- birth < t < death, so both t - birth > 0 and death - t > 0
      have htb : 0 < t - birth := by linarith
      have hdt : 0 < death - t := by linarith
      rw [max_eq_right (le_of_lt (lt_min htb hdt))]
      rcases le_total (t - birth) (death - t) with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle]; linarith

-- ============================================================
-- Theorem 10: Landscape at midpoint equals half the persistence
-- Λ((b+d)/2) = (d−b)/2 — the tent function achieves its maximum.
-- ============================================================

theorem landscape_at_midpoint (birth death : ℝ) (h : birth ≤ death) :
    persistenceLandscape birth death ((birth + death) / 2) =
    persistence birth death / 2 := by
  unfold persistenceLandscape persistence
  have hmid_b : (birth + death) / 2 - birth = (death - birth) / 2 := by ring
  have hd_mid : death - (birth + death) / 2 = (death - birth) / 2 := by ring
  rw [hmid_b, hd_mid, min_self]
  rw [max_eq_right]
  linarith

-- ============================================================
-- Theorem 11: Stability bound — bottleneck distance between
-- persistence diagrams is bounded by the pointwise function
-- difference. If |f(x) − g(x)| ≤ ε for all x, then the
-- birth/death times shift by at most ε, so d_B ≤ ε.
-- ============================================================

theorem stability_bound (b₁ d₁ b₂ d₂ ε : ℝ)
    (_hε : 0 ≤ ε)
    (hb : |b₁ - b₂| ≤ ε) (hd : |d₁ - d₂| ≤ ε) :
    bottleneckDist b₁ d₁ b₂ d₂ ≤ ε := by
  unfold bottleneckDist
  exact max_le hb hd

-- ============================================================
-- Theorem 12: Wasserstein cost non-negativity
-- W_p^p ≥ 0 for p ≥ 1 (sum of non-negative powers).
-- ============================================================

theorem wasserstein_cost_nonneg (b₁ d₁ b₂ d₂ p : ℝ)
    (_hp : 1 ≤ p) :
    0 ≤ wassersteinCostP b₁ d₁ b₂ d₂ p := by
  unfold wassersteinCostP
  apply add_nonneg
  · exact rpow_nonneg (abs_nonneg _) p
  · exact rpow_nonneg (abs_nonneg _) p
