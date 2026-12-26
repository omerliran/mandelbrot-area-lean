module

public import MandelbrotArea.MarkedJoinBasic
import MandelbrotArea.MarkedJoinFiber
import MandelbrotArea.PrimaryLiftSame
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lifting peripheral classes

Choose a small sphere around the initial point missing the fiber of
its projection. A representative downstairs that avoids the image
of this sphere lifts into the ball, with all inverse marks retained.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {γ : C(I,ℂ)} {P : ℂ ≃ₜ ℂ}

public theorem Cycles.peripheral (h : Cycles m x P) (p : 0 < m) (j : ℕ)
    (e : Peripheral (labels m x) ((projectPath x P)^[j] γ)) :
    Peripheral ((P ∘ quad x)^[j] ⁻¹' labels m x) γ := by
  intro W hw
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨l,hl,lr,miss⟩ := fiber_sphere x P j (((projectPath x P)^[j] γ) 0) (γ 0) hr
  have c : Continuous (P ∘ quad x) := P.continuous.comp (by unfold quad; fun_prop)
  have k := (isCompact_sphere (γ 0) l).image (c.iterate j)
  obtain ⟨η,v,small⟩ := e _ (k.isClosed.isOpen_compl.mem_nhds miss)
  obtain ⟨ξ,same,rfl⟩ := h.lift_iterate p j v
  refine ⟨ξ,same,?_⟩
  intro t
  apply sub
  apply ball_subset_ball lr.le
  rw [mem_ball]
  by_contra! far
  have start : dist (ξ 0) (γ 0) ≤ l := by rw [same.zero,dist_self]; exact hl.le
  have cont : Continuous (fun u => dist (ξ u) (γ 0)) := ξ.continuous.dist continuous_const
  obtain ⟨u,eq⟩ := intermediate_value_univ 0 t cont (show l ∈ Icc _ _ from ⟨start,far⟩)
  exact small u ⟨ξ u,mem_sphere.mpr eq,(project_iterate x P j ξ u).symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
