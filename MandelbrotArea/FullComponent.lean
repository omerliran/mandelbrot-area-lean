module

public import MandelbrotArea.DecayMultiplier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The attracting component is the full connected component of the interior

The multiplier bound puts a neighborhood inside the image of a
compact subdisk whenever an interior point is approached through a
fixed attracting component.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

open CenterCount
variable (b : ↑centers)

public lemma decay_center : b.val ∈ decay (jump (index b)) := by
  have o := component_open (componentOf b).property
  obtain ⟨r,p,u⟩ := Metric.isOpen_iff.mp o _ (center_mem b)
  refine ⟨r/2,half_pos p,1,one_pos,fun j _ z m ↦ ?_⟩
  have w := fast (index_spec b).1 (u.trans (component_sub _))
    (ball_subset_ball (by linarith : r/2 ≤ r) m) j
  have h := pow_le_pow_left₀ (div_nonneg dist_nonneg p.le)
    (show dist z b.val / r ≤ 1/2 from (div_le_iff₀ p).mpr (by linarith [mem_ball.mp m])) (j+1)
  have l := h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j))
  rw [Nat.mul_one,div_eq_mul_one_div (4:ℝ),← one_pow j,← div_pow]
  exact w.trans (mul_le_mul_of_nonneg_left l (by norm_num))

public theorem decay_region :
    connectedComponentIn (interior M) b.val ⊆ decay (jump (index b)) := by
  have m := interior_maximal (component_sub _) (component_open (componentOf b).property) (center_mem b)
  refine spread isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (jump_analytic _) ?_ (decay_center b) (mem_connectedComponentIn m)
  intro j w hw
  exact (norm_sub_le _ _).trans (by
    linarith [stage_bound hw (index b) (j+1),stage_bound hw (index b) j])

public lemma inside_limit (d : z ∈ decay (jump (index b)))
    (m : z ∈ closure (componentOf b).val) : z ∈ (componentOf b).val := by
  obtain ⟨r,B,p,_,l,t⟩ := calibrated b d
  let K := (inverseBranch b).g '' closedBall 0 B
  have sub : closedBall (0:ℂ) B ⊆ ball 0 1 := closedBall_subset_ball l
  have cp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((inverseBranch b).analytic.continuousOn.mono sub)
  have u : K ⊆ (componentOf b).val :=
    (image_mono sub).trans ((inverseBranch b).image (center_mem b))
  apply u
  by_contra e
  obtain ⟨x,⟨g,w⟩,h⟩ := mem_closure_iff.mp m _ (isOpen_ball.inter cp.isClosed.isOpen_compl)
    ⟨mem_ball_self p,e⟩
  rw [← branch_onto b] at h
  obtain ⟨i,v,rfl⟩ := h
  exact w ⟨i,mem_closedBall_zero_iff.mpr (t _ v g),rfl⟩

public theorem full_component :
    (componentOf b).val = connectedComponentIn (interior M) b.val := by
  have o := component_open (componentOf b).property
  have s := interior_maximal (component_sub _) o
  have h : IsPreconnected (componentOf b).val := isPreconnected_connectedComponentIn
  exact Subset.antisymm (h.subset_connectedComponentIn (center_mem b) s)
    (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset o
      ⟨b.val,mem_connectedComponentIn (s (center_mem b)),center_mem b⟩
      (fun _ g ↦ inside_limit b (decay_region b g.2) g.1))

end
end MandelbrotArea.Periods.ReturnRatio
