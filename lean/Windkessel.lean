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

end CRB
