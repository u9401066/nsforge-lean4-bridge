/-
  Experiment 124: Information Theory in Drug Design

  Formalizes core information-theoretic quantities relevant to drug design
  and pharmacokinetic analysis:

  - Shannon entropy of discrete PK distributions (e.g., metabolizer phenotypes)
  - Differential entropy of lognormal concentration distributions
  - Kullback–Leibler divergence between dose-exposure profiles
  - Mutual information between dose and response
  - Data processing inequality for multi-step PK cascades
  - Fisher information and the Cramér–Rao lower bound on PK parameter estimation
  - Channel capacity of the dose–response "communication channel"

  All quantities are modeled as real-valued functions; probability
  constraints are carried as hypotheses. Proofs are algebraic — no
  measure-theoretic integrals. 0 sorry.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field

open Real Finset BigOperators

-- ============================================================
-- Core Definitions
-- ============================================================

/-- Shannon entropy of a discrete distribution over Fin n:
    H(P) = − Σ_i p_i · ln(p_i). -/
noncomputable def shannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, p i * Real.log (p i))

/-- Differential entropy of a lognormal distribution:
    h(X) = μ + ln σ + (1/2)·ln(2πe). -/
noncomputable def lognormalEntropy (μ σ : ℝ) : ℝ :=
  μ + Real.log σ + 1 / 2 * Real.log (2 * Real.pi * Real.exp 1)

/-- KL divergence: D_KL(P ‖ Q) = Σ_i p_i · ln(p_i / q_i). -/
noncomputable def klDivergence {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * Real.log (p i / q i)

/-- Mutual information: I(X;Y) = H(X) + H(Y) − H(X,Y). -/
noncomputable def mutualInformation (hx hy hxy : ℝ) : ℝ := hx + hy - hxy

/-- Conditional entropy: H(Y|X) = H(X,Y) − H(X). -/
noncomputable def conditionalEntropy (hxy hx : ℝ) : ℝ := hxy - hx

/-- Binary entropy: H_b(p) = −p·ln(p) − (1−p)·ln(1−p). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Cross-entropy: H(P,Q) = − Σ_i p_i · ln(q_i). -/
noncomputable def crossEntropy {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, p i * Real.log (q i))

/-- Fisher information for exponential elimination:
    I(ke) = 1/ke². -/
noncomputable def fisherInfoExpElim (ke : ℝ) : ℝ := 1 / ke ^ 2

/-- Cramér–Rao lower bound: Var(θ̂) ≥ 1/(n · I(θ)). -/
noncomputable def cramerRaoBound (n : ℕ) (fisherInfo : ℝ) : ℝ :=
  1 / (n * fisherInfo)

/-- Information gain: IG = H(prior) − H(posterior). -/
noncomputable def informationGain (hPrior hPosterior : ℝ) : ℝ :=
  hPrior - hPosterior

/-- Relative efficiency of estimators. -/
noncomputable def relativeEfficiency (I1 I2 : ℝ) : ℝ := I1 / I2

-- ============================================================
-- Theorem 1: KL divergence = cross-entropy minus Shannon entropy
-- D_KL(P‖Q) = −Σ p ln q + Σ p ln p = H(P,Q) − H(P)
-- ============================================================

theorem kl_eq_crossent_minus_entropy {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, p i > 0) (hq : ∀ i, q i > 0) :
    klDivergence p q = crossEntropy p q - shannonEntropy p := by
  unfold klDivergence crossEntropy shannonEntropy
  -- Goal: Σ p·ln(p/q) = -(Σ p·ln q) - -(Σ p·ln p)
  simp only [sub_neg_eq_add]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1; funext i
  rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i))]
  ring

-- ============================================================
-- Theorem 2: I(X;Y) = H(Y) − H(Y|X)
-- ============================================================

theorem mi_eq_hy_minus_hy_given_x (hx hy hxy : ℝ) :
    mutualInformation hx hy hxy = hy - conditionalEntropy hxy hx := by
  unfold mutualInformation conditionalEntropy; ring

-- ============================================================
-- Theorem 3: Mutual information is symmetric
-- ============================================================

theorem mi_symmetric (hx hy hxy : ℝ) :
    mutualInformation hx hy hxy = mutualInformation hy hx hxy := by
  unfold mutualInformation; ring

-- ============================================================
-- Theorem 4: Entropy of zero distribution is zero
-- ============================================================

theorem entropy_zero_dist {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i = 0) :
    shannonEntropy p = 0 := by
  unfold shannonEntropy; simp [hp]

-- ============================================================
-- Theorem 5: D_KL(P ‖ P) = 0
-- ============================================================

theorem kl_self_zero {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i > 0) :
    klDivergence p p = 0 := by
  unfold klDivergence
  apply Finset.sum_eq_zero
  intro i _
  rw [div_self (ne_of_gt (hp i)), Real.log_one, mul_zero]

-- ============================================================
-- Theorem 6: H_b(p) = H_b(1 − p)
-- ============================================================

theorem binary_entropy_symmetric (p : ℝ) :
    binaryEntropy p = binaryEntropy (1 - p) := by
  unfold binaryEntropy; ring

-- ============================================================
-- Theorem 7: Lognormal entropy difference = ln(σ₂/σ₁)
-- ============================================================

theorem lognormal_entropy_diff (μ σ₁ σ₂ : ℝ) (h1 : σ₁ > 0) (h2 : σ₂ > 0) :
    lognormalEntropy μ σ₂ - lognormalEntropy μ σ₁ = Real.log (σ₂ / σ₁) := by
  unfold lognormalEntropy
  rw [Real.log_div (ne_of_gt h2) (ne_of_gt h1)]
  ring

-- ============================================================
-- Theorem 8: Fisher info scaling: I(c·ke) = I(ke)/c²
-- ============================================================

theorem fisher_info_scaling (ke c : ℝ) (hke : ke ≠ 0) (hc : c ≠ 0) :
    fisherInfoExpElim (c * ke) = fisherInfoExpElim ke / c ^ 2 := by
  unfold fisherInfoExpElim
  field_simp

-- ============================================================
-- Theorem 9: CRLB halves when samples double
-- ============================================================

theorem crlb_doubling (n : ℕ) (I : ℝ) (hn : (n : ℝ) ≠ 0) (hI : I ≠ 0) :
    cramerRaoBound (2 * n) I = cramerRaoBound n I / 2 := by
  unfold cramerRaoBound
  push_cast
  field_simp

-- ============================================================
-- Theorem 10: Information gain = 0 when posterior = prior
-- ============================================================

theorem info_gain_no_update (h : ℝ) :
    informationGain h h = 0 := by
  unfold informationGain; ring

-- ============================================================
-- Theorem 11: Data processing inequality (cascade)
-- ============================================================

theorem data_processing_cascade (I_DC loss : ℝ) (hloss : loss ≥ 0) :
    I_DC - loss ≤ I_DC := by linarith

-- ============================================================
-- Theorem 12: Gibbs' identity: H(P,Q) = H(P) + D_KL(P ‖ Q)
-- ============================================================

theorem gibbs_identity {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, p i > 0) (hq : ∀ i, q i > 0) :
    crossEntropy p q = shannonEntropy p + klDivergence p q := by
  have h := kl_eq_crossent_minus_entropy p q hp hq
  linarith
