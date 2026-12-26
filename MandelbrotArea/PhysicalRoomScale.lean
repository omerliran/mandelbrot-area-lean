module

public import MandelbrotArea.PhysicalRoomBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing the two chart radii at the physical scale
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {U V K : Set ℂ} {x : ℂ} {d₀ α C a₀ : ℝ}

/-- The source radius and its square satisfy the same linear bounds in
the physical scale. Comparing them eliminates that scale. -/
public lemma radius_bounds (p : 0 < α) (q : 0 < C) (w : 0 < d₀) (z : 0 ≤ a₀)
    (l : α/2*d₀ ≤ a₀) (t : a₀ ≤ 2*C*d₀) (u : α/2*d₀ ≤ a₀^2)
    (v : a₀^2 ≤ 2*C*d₀) :
    α/(4*C) ≤ a₀ ∧ (α/(4*C))^2 ≤ a₀^2 ∧ d₀ ≤ 8*C/α^2 := by
  have b : α/(4*C) ≤ a₀ := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ w
    linarith only [u,mul_le_mul_of_nonneg_right t z]
  refine ⟨b,pow_le_pow_left₀ (by positivity) b 2,?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ w
  linarith only [v,pow_le_pow_left₀ (by positivity) l 2]

/-- The target contains the origin, so its outer radius must be positive. -/
public lemma Room.diam (h : Room α C m x K U V) (p : 0 < C) : 0 < Metric.diam K := by
  have t := h.base.returnMap
  have a := mem_ball.mp (h.outside (t.inside (subset_closure t.critical_mem)))
  rw [dist_self] at a
  exact pos_of_mul_pos_right a p.le

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
