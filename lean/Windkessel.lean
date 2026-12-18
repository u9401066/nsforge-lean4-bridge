import Mathlib.Tactic

namespace CRB

/-- An unchanged pressure and its derivative are compatible with a family of R, C and inflow. -/
theorem windkessel_scaling {C dP Q P Pv R k : ℝ}
    (hR : 0 < R) (hk : 0 < k) (h : C * dP = Q - (P - Pv) / R) :
    (k * C) * dP = k * Q - (P - Pv) / (R / k) := by
  calc
    (k * C) * dP = k * (C * dP) := by ring
    _ = k * (Q - (P - Pv) / R) := by rw [h]
    _ = k * Q - (P - Pv) / (R / k) := by
      field_simp [ne_of_gt hR, ne_of_gt hk]

/-- Two synchronous displays at times 0 and 1, in the same pressure unit.
The latent common signal s may itself contain an arbitrary shared offset.
The first display has local offset l at time 0 and l + change at time 1.
No prior pressure bounds or stochastic independence are assumed. -/
def PairedPressureCompatible (a₀ a₁ b₀ b₁ change ε : ℝ) : Prop :=
  ∃ s₀ s₁ l : ℝ,
    |a₀ - (s₀ + l)| ≤ ε ∧ |a₁ - (s₁ + l + change)| ≤ ε ∧
    |b₀ - s₀| ≤ ε ∧ |b₁ - s₁| ≤ ε

/-- Sharp feasibility test with the same absolute error bound on all four
readings. Sufficiency constructs a simultaneous witness, including equality. -/
theorem paired_pressure_iff (a₀ a₁ b₀ b₁ change ε : ℝ) :
    PairedPressureCompatible a₀ a₁ b₀ b₁ change ε ↔
      |(a₁ - a₀) - (b₁ - b₀) - change| ≤ 4 * ε := by
  constructor
  · rintro ⟨s₀, s₁, l, ha₀, ha₁, hb₀, hb₁⟩
    rw [abs_le] at ha₀ ha₁ hb₀ hb₁ ⊢
    constructor <;> linarith
  · intro h
    let t := ((a₁ - a₀) - (b₁ - b₀) - change) / 4
    refine ⟨b₀ - t, b₁ + t, a₀ - (b₀ - t) + t, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [abs_le] at h ⊢
      dsimp [t]
      constructor <;> linarith

/-- Independent arbitrary common shifts at both times leave the entire set of
feasible local changes invariant. This does not establish monitor accuracy. -/
theorem paired_pressure_common_shift (a₀ a₁ b₀ b₁ change ε k₀ k₁ : ℝ) :
    PairedPressureCompatible (a₀ + k₀) (a₁ + k₁) (b₀ + k₀) (b₁ + k₁) change ε ↔
    PairedPressureCompatible a₀ a₁ b₀ b₁ change ε := by
  rw [paired_pressure_iff, paired_pressure_iff]
  ring_nf

end CRB
