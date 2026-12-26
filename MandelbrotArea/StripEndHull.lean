module

public import MandelbrotArea.StripEndBasic
import MandelbrotArea.SimpleDomain
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Disk coordinates from a connected frontier

The hull of a compact continuum in the domain cannot contain the
entire frontier, by the maximum principle for the identity. Since its
own frontier lies in the continuum, connectedness then separates the
domain frontier from the hull.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {x : ℂ}

public theorem disk_of_connected_frontier (o : IsOpen U) (v : IsPreconnected U)
    (b : Bornology.IsBounded U) (c : IsConnected (frontier U)) (m : x ∈ U) :
    ∃ g, DiskMap g U ∧ g 0 = x := by
  apply riemann o v b m
  intro K s k a
  obtain ⟨y,i,q⟩ := k.exists_isMaxOn a.nonempty continuous_norm.continuousOn
  have far : (frontier U ∩ (Envelope.solid K)ᶜ).Nonempty := by
    by_contra e
    have bound (z : ℂ) (h : z ∈ frontier U) : ‖id z‖ ≤ ‖y‖ := by
      have t : z ∈ Envelope.solid K := by
        by_contra n
        exact e ⟨z,h,n⟩
      exact t id differentiable_id _ (norm_nonneg y) (fun _ j => q j)
    have sub : U ⊆ closedBall (0:ℂ) ‖y‖ := fun _ h => mem_closedBall_zero_iff.mpr
      (Complex.norm_le_of_forall_mem_frontier_norm_le b
        (differentiable_id (𝕜 := ℂ)).diffContOnCl bound (subset_closure h))
    have t := interior_maximal sub o (s i)
    rw [interior_closedBall',mem_ball_zero_iff] at t
    exact t.false
  have sep : frontier U ⊆ (Envelope.solid K)ᶜ := by
    refine c.isPreconnected.subset_of_closure_inter_subset
      (Envelope.closed K).isOpen_compl far ?_
    rintro z ⟨l,h⟩ t
    rw [closure_compl] at l
    rw [o.frontier_eq] at h
    exact h.2 (s (Envelope.rim k.isClosed ⟨subset_closure t,l⟩))
  refine (solid_connected k a).isPreconnected.subset_of_closure_inter_subset o
    ⟨y,Envelope.subset K i,s i⟩ ?_
  rintro z ⟨l,t⟩
  by_contra n
  exact sep (show z ∈ frontier U by rw [o.frontier_eq]; exact ⟨l,n⟩) t

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
