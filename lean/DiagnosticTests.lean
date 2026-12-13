/-
SPDX-License-Identifier: Apache-2.0
Selected material by Takashi Ogawa (2026).
Source: https://github.com/takashi-ogawa-md/diagnostic-tests-lean/tree/5a2b7c44af8c7f6a8a225870b996863957b6ce2a
License: licenses/diagnostic-tests-lean.txt
Modified for Bridge: combined excerpts, narrowed imports, isolated namespace
and adjusted sections/attributes. The local file is checked independently.
-/
import Mathlib.Tactic

namespace ClinicalReuse.DiagTest

noncomputable section

-- DiagTest/Basic.lean

noncomputable def postProb (π a b : ℝ) : ℝ := π * a / (π * a + (1 - π) * b)

noncomputable def lrPos (se sp : ℝ) : ℝ := se / (1 - sp)

noncomputable def odds (p : ℝ) : ℝ := p / (1 - p)

noncomputable def oddsToProb (o : ℝ) : ℝ := o / (1 + o)

private lemma den_pos {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    0 < π * a + (1 - π) * b := by
  have : 0 < (1 - π) * b := mul_pos (by linarith) hb
  nlinarith [mul_nonneg hπ0 ha]

/-- Complement of the post-test probability (denominator nonzero). -/
theorem one_sub_postProb {π a b : ℝ} (h : π * a + (1 - π) * b ≠ 0) :
    1 - postProb π a b = (1 - π) * b / (π * a + (1 - π) * b) := by
  unfold postProb; field_simp; ring

/-- Odds to probability undoes probability to odds (`p ≠ 1`). -/
theorem oddsToProb_odds {p : ℝ} (hp : p ≠ 1) : oddsToProb (odds p) = p := by
  have h : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  unfold oddsToProb odds; field_simp; ring_nf

/-- Bayes' rule in odds form: post-test odds = pre-test odds × `a / b`
(`0 ≤ π < 1`, `a ≥ 0`, `b > 0`). -/
theorem odds_postProb {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    odds (postProb π a b) = odds π * (a / b) := by
  have hD := den_pos hπ0 hπ1 ha hb
  have h1 : 1 - π ≠ 0 := by linarith
  unfold odds
  rw [one_sub_postProb hD.ne']
  unfold postProb
  field_simp

/-- For `0 ≤ π < 1`, `a ≥ 0`, `b > 0`: the post-test probability is read off the post-test
odds (Fagan nomogram form). -/
theorem postProb_eq_oddsToProb {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (ha : 0 ≤ a)
    (hb : 0 < b) : postProb π a b = oddsToProb (odds π * (a / b)) := by
  have hD := den_pos hπ0 hπ1 ha hb
  rw [← odds_postProb hπ0 hπ1 ha hb, oddsToProb_odds]
  intro h
  have h2 : postProb π a b < 1 := by
    unfold postProb
    rw [div_lt_one hD]
    nlinarith [mul_pos (show (0:ℝ) < 1 - π by linarith) hb]
  linarith

theorem lrPos_mul (se₁ sp₁ se₂ sp₂ : ℝ) :
    (se₁ * se₂) / ((1 - sp₁) * (1 - sp₂)) = lrPos se₁ sp₁ * lrPos se₂ sp₂ := by
  unfold lrPos; rw [mul_div_mul_comm]

theorem odds_postProb_indep {π se₁ sp₁ se₂ sp₂ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1)
    (hse₁ : 0 ≤ se₁) (hsp₁ : sp₁ < 1) (hse₂ : 0 ≤ se₂) (hsp₂ : sp₂ < 1) :
    odds (postProb π (se₁ * se₂) ((1 - sp₁) * (1 - sp₂)))
      = odds π * lrPos se₁ sp₁ * lrPos se₂ sp₂ := by
  rw [odds_postProb hπ0 hπ1 (mul_nonneg hse₁ hse₂)
    (mul_pos (by linarith) (by linarith)), lrPos_mul, mul_assoc]

-- DiagTest/Combination.lean

/-- Joint distribution of two binary events, given by the four cells of the 2×2 table. -/
structure Table2 where
  /-- `P(A ∩ B)` -/
  p11 : ℝ
  /-- `P(A ∩ Bᶜ)` -/
  p10 : ℝ
  /-- `P(Aᶜ ∩ B)` -/
  p01 : ℝ
  /-- `P(Aᶜ ∩ Bᶜ)` -/
  p00 : ℝ
  h11 : 0 ≤ p11
  h10 : 0 ≤ p10
  h01 : 0 ≤ p01
  h00 : 0 ≤ p00
  sum_eq : p11 + p10 + p01 + p00 = 1

namespace Table2

variable (t : Table2)

/-- `P(A)` -/
def pA : ℝ := t.p11 + t.p10
/-- `P(B)` -/
def pB : ℝ := t.p11 + t.p01
/-- `P(A ∪ B)` -/
def pOr : ℝ := t.p11 + t.p10 + t.p01
/-- Covariance of the indicators of `A` and `B`: `P(A ∩ B) − P(A) P(B)`. -/
def cov : ℝ := t.p11 - t.pA * t.pB

theorem pA_mem_Icc : t.pA ∈ Set.Icc (0:ℝ) 1 := by
  have := t.sum_eq; have := t.h11; have := t.h10; have := t.h01; have := t.h00
  constructor <;> unfold pA <;> linarith

theorem pB_mem_Icc : t.pB ∈ Set.Icc (0:ℝ) 1 := by
  have := t.sum_eq; have := t.h11; have := t.h10; have := t.h01; have := t.h00
  constructor <;> unfold pB <;> linarith

/-- `P(Aᶜ ∩ Bᶜ) = 1 − P(A) − P(B) + P(A ∩ B)`. -/
theorem p00_eq : t.p00 = 1 - t.pA - t.pB + t.p11 := by
  have := t.sum_eq; unfold pA pB; linarith

/-- Fréchet upper bound `P(A ∩ B) ≤ min(P(A), P(B))`. -/
theorem p11_le_min : t.p11 ≤ min t.pA t.pB := by
  have := t.h10; have := t.h01
  exact le_min (by unfold pA; linarith) (by unfold pB; linarith)

/-- Fréchet lower bound `max(0, P(A) + P(B) − 1) ≤ P(A ∩ B)`. -/
theorem max_le_p11 : max 0 (t.pA + t.pB - 1) ≤ t.p11 := by
  have := t.h00; have := t.p00_eq
  exact max_le t.h11 (by linarith)

end Table2

-- DiagTest/Sequential.lean

theorem postProb_le_postProb {π a a' b b' : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (ha : 0 ≤ a)
    (haa : a ≤ a') (hb' : 0 ≤ b') (hbb : b' ≤ b) : postProb π a b ≤ postProb π a' b' := by
  unfold postProb
  have h1π : 0 ≤ 1 - π := by linarith
  have hD : 0 ≤ π * a + (1 - π) * b := add_nonneg (mul_nonneg hπ0 ha) (mul_nonneg h1π (by linarith))
  have hD' : 0 ≤ π * a' + (1 - π) * b' :=
    add_nonneg (mul_nonneg hπ0 (by linarith)) (mul_nonneg h1π hb')
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact div_nonneg (mul_nonneg hπ0 (by linarith)) hD'
  rcases hD'.eq_or_lt with h0' | h0'
  · have e : π * a' = 0 := by nlinarith [mul_nonneg hπ0 (show 0 ≤ a' by linarith), mul_nonneg h1π hb']
    have e2 : π * a = 0 := by nlinarith [mul_nonneg hπ0 ha, mul_le_mul_of_nonneg_left haa hπ0]
    rw [e2, zero_div, e, zero_div]
  rw [div_le_div_iff₀ h0 h0']
  have hk : a * b' ≤ a' * b := mul_le_mul haa hbb hb' (by linarith)
  nlinarith [mul_nonneg (mul_nonneg hπ0 h1π) (sub_nonneg.mpr hk)]

theorem postProb_mem_Icc {π a b aLo aHi bLo bHi : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (haLo : 0 ≤ aLo) (hbLo : 0 ≤ bLo) (ha : a ∈ Set.Icc aLo aHi) (hb : b ∈ Set.Icc bLo bHi) :
    postProb π a b ∈ Set.Icc (postProb π aLo bHi) (postProb π aHi bLo) :=
  ⟨postProb_le_postProb hπ0 hπ1 haLo ha.1 (by linarith [hb.1]) hb.2,
   postProb_le_postProb hπ0 hπ1 (by linarith [ha.1]) ha.2 hbLo hb.1⟩

/-- Post-test probability after two positive results: `d` is the table of the two tests'
positive results in the diseased, `n` in the non-diseased. A total function: when two positive
results have probability `π · d.p₁₁ + (1 − π) · n.p₁₁ = 0`, its value is 0 by `x / 0 = 0`,
which is not a clinical post-test probability. -/
noncomputable def bothPos (π : ℝ) (d n : Table2) : ℝ := postProb π d.p11 n.p11

/-- Lower Fréchet bound of `bothPos`, in terms of the sensitivities `se₁, se₂` and the
false-positive rates `f₁ = 1 − sp₁`, `f₂ = 1 − sp₂`. -/
noncomputable def bothPosLower (π se₁ se₂ f₁ f₂ : ℝ) : ℝ :=
  postProb π (max 0 (se₁ + se₂ - 1)) (min f₁ f₂)

/-- Upper Fréchet bound of `bothPos`. -/
noncomputable def bothPosUpper (π se₁ se₂ f₁ f₂ : ℝ) : ℝ :=
  postProb π (min se₁ se₂) (max 0 (f₁ + f₂ - 1))

/-- For `0 ≤ π ≤ 1`: Fréchet bounds of the total function `bothPos` (the post-test probability
after two positive results), `bothPosLower ≤ bothPos ≤ bothPosUpper`. These are lower and upper
bounds; the theorem does not say that every value between them occurs. For example, for
`π = 1/2`, `se₁ = se₂ = 1/2`, `f₁ = f₂ = 0` the bounds are 0 and 1, but every pair of tables gives
0 or 1, and only 1 is a clinical post-test probability (the value 0 needs `P(both +) = 0`). -/
theorem bothPos_mem_Icc {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (d n : Table2) :
    bothPos π d n ∈ Set.Icc (bothPosLower π d.pA d.pB n.pA n.pB)
      (bothPosUpper π d.pA d.pB n.pA n.pB) :=
  postProb_mem_Icc hπ0 hπ1 (le_max_left _ _) (le_max_left _ _)
    ⟨d.max_le_p11, d.p11_le_min⟩ ⟨n.max_le_p11, n.p11_le_min⟩

/-- Conditional independence (`c_D = c_N = 0`) gives the product formula for "both positive":
the post-test odds are the pre-test odds times `LR₁+ · LR₂+`, with `sp_i = 1 − f_i`
(`0 ≤ π < 1`, false-positive rates `n.pA, n.pB > 0`). -/
theorem odds_bothPos_of_indep {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) {d n : Table2}
    (hd : d.cov = 0) (hn : n.cov = 0) (hf₁ : 0 < n.pA) (hf₂ : 0 < n.pB) :
    odds (bothPos π d n) = odds π * lrPos d.pA (1 - n.pA) * lrPos d.pB (1 - n.pB) := by
  have ea : d.p11 = d.pA * d.pB := by unfold Table2.cov at hd; linarith
  have eb : n.p11 = (1 - (1 - n.pA)) * (1 - (1 - n.pB)) := by unfold Table2.cov at hn; linarith
  rw [bothPos, ea, eb]
  exact odds_postProb_indep hπ0 hπ1 d.pA_mem_Icc.1 (by linarith) d.pB_mem_Icc.1 (by linarith)

/-- The true likelihood ratio of "both positive" is the product of the two likelihood ratios
times the ratio of the dependence factors `a / (se₁ se₂)` (diseased) and `b / (f₁ f₂)`
(non-diseased). Real-number form, with `se₁, se₂, f₁, f₂ ≠ 0`. It is an identity of real
numbers and also holds for `b = 0`: then both sides are 0 by `x / 0 = 0`, and this 0 is not a
clinical likelihood ratio (for `a > 0` the ratio `a / b` would be `+∞`, for `a = 0` it is
undefined). Read clinically it needs `b > 0`. -/
theorem div_eq_lr_mul_lr_mul {a b se₁ se₂ f₁ f₂ : ℝ} (hs₁ : se₁ ≠ 0) (hs₂ : se₂ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    a / b = (se₁ / f₁) * (se₂ / f₂) * ((a / (se₁ * se₂)) / (b / (f₁ * f₂))) := by
  rcases eq_or_ne b 0 with hb | hb
  · simp [hb]
  field_simp

/-- Table form: `P(both + | D) / P(both + | no D) = LR₁+ · LR₂+ · ρ_D / ρ_N`, with
`ρ_D = d.p₁₁ / (se₁ se₂)`, `ρ_N = n.p₁₁ / (f₁ f₂)` (sensitivities and false-positive rates
nonzero). Also an identity of real numbers that holds for `n.p₁₁ = 0`; there both sides are 0 by
`x / 0 = 0`, which is not a clinical likelihood ratio. Read clinically it needs `n.p₁₁ > 0`
(as in `odds_bothPos`). -/
theorem jointLR_eq (d n : Table2) (hs₁ : d.pA ≠ 0) (hs₂ : d.pB ≠ 0) (hf₁ : n.pA ≠ 0)
    (hf₂ : n.pB ≠ 0) :
    d.p11 / n.p11 = lrPos d.pA (1 - n.pA) * lrPos d.pB (1 - n.pB) *
      ((d.p11 / (d.pA * d.pB)) / (n.p11 / (n.pA * n.pB))) := by
  simp only [lrPos, sub_sub_cancel]
  exact div_eq_lr_mul_lr_mul hs₁ hs₂ hf₁ hf₂

/-- Odds form of the deviation: post-test odds = pre-test odds × `LR₁+ · LR₂+ · ρ_D / ρ_N`
(`0 ≤ π < 1`, `n.p₁₁ > 0`, sensitivities and false-positive rates nonzero). -/
theorem odds_bothPos (d n : Table2) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hb : 0 < n.p11)
    (hs₁ : d.pA ≠ 0) (hs₂ : d.pB ≠ 0) (hf₁ : n.pA ≠ 0) (hf₂ : n.pB ≠ 0) :
    odds (bothPos π d n) = odds π * (lrPos d.pA (1 - n.pA) * lrPos d.pB (1 - n.pB) *
      ((d.p11 / (d.pA * d.pB)) / (n.p11 / (n.pA * n.pB)))) := by
  rw [bothPos, odds_postProb hπ0 hπ1 d.h11 hb, jointLR_eq d n hs₁ hs₂ hf₁ hf₂]

end
end ClinicalReuse.DiagTest
