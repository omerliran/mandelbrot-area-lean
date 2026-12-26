module

public import MandelbrotArea.StripEndGrowth
import Mathlib.Analysis.Complex.AbsMax

/-!
# Clearance from a bound on distances along the frontier
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U K : Set ℂ} {y : ℂ} {N : ℕ}

public theorem boundary_dist (o : IsOpen U) (w : Bornology.IsBounded U)
    (k : K ⊆ U) (m : y ∈ U)
    (e : ∀ x ∈ frontier U, ∀ z ∈ frontier U, dist x y ≤ 4^N * dist z y) :
    ball y (clearance N * Metric.diam K) ⊆ U := by
  intro x hx
  have pos := dist_nonneg.trans_lt (mem_ball.mp hx)
  refine (convex_ball y _).isPreconnected.subset_of_closure_inter_subset o
    ⟨y,mem_ball_self pos,m⟩ ?_ hx
  rintro z ⟨hz,b⟩
  by_contra n
  have fr : z ∈ frontier U := ⟨hz,fun j => n (interior_subset j)⟩
  have sub : K ⊆ closedBall y (4^N * dist z y) := by
    intro v hv
    rw [mem_closedBall,dist_eq_norm]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun u => u - y)
      w (differentiable_id.sub_const y).diffContOnCl ?_ (subset_closure (k hv))
    exact fun u hu => (dist_eq_norm u y) ▸ e u hu z fr
  apply (mem_ball.mp b).not_ge
  have p : (0:ℝ) < 4^N := pow_pos (by norm_num) _
  rw [clearance,one_div,inv_mul_eq_div,div_le_iff₀' (mul_pos zero_lt_two p),mul_assoc]
  exact diam_le_of_subset_closedBall (mul_nonneg p.le dist_nonneg) sub

end MandelbrotArea.Periods.Renorm.Coverage.Surface
