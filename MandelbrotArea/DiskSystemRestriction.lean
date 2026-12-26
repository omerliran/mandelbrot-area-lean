module

public import MandelbrotArea.DiskSystemInitial
import MandelbrotArea.CommonReturnPull
import MandelbrotArea.SimpleLift
import MandelbrotArea.SimpleSeparate

/-!
# Restricting a physical return to a smaller target

The pullback inside the old source is connected. It is therefore the
central component of the entire preimage, where avoidance of the earlier
critical values gives the pointed quadratic lift.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- The central restriction over a smaller disk remains quadratic-like
when its closed source lies inside that disk. -/
public theorem subrestriction (h : QuadraticLike ((quad c)^[m+1]) U V) (t : Round W)
    (a : W ⊆ V) (d : Bornology.IsBounded W) (v : (quad c)^[m+1] 0 ∈ W)
    (e : ∀ i : ℕ, 0 < i → i < m+1 → (quad c)^[i] 0 ∉ W)
    (s : closure (U ∩ (quad c)^[m+1] ⁻¹' W) ⊆ W) :
    QuadraticLike ((quad c)^[m+1]) (U ∩ (quad c)^[m+1] ⁻¹' W) W := by
  let f := (quad c)^[m+1]
  obtain ⟨g,dg⟩ := t
  obtain ⟨χ,dc,z⟩ := riemann (Round.opened ⟨g,dg⟩) (Round.connected ⟨g,dg⟩) d v
    (disk_hull dg)
  obtain ⟨φ,ψ,b,l,o,r⟩ := h.degree_two
  have old : Lift f ψ U V := ⟨l,φ,b,o,r⟩
  have cont : Continuous f := continuousOn_univ.mp (iterate_entire c (m+1)).continuousOn
  have component : U ∩ f ⁻¹' W = connectedComponentIn (f ⁻¹' W) 0 := by
    obtain ⟨α,p,_⟩ := pull_disk h dg a d v
    have connected : IsPreconnected (U ∩ f ⁻¹' W) := Round.connected ⟨α,p⟩
    refine Subset.antisymm (connected.subset_connectedComponentIn
      ⟨h.critical_mem,v⟩ inter_subset_right) (subset_inter ?_ (connectedComponentIn_subset _ _))
    rw [old.component cont]
    exact connectedComponentIn_mono 0 (preimage_mono a)
  have small : Lift f χ (U ∩ f ⁻¹' W) W := by
    rw [component]
    exact Coverage.lift (Nat.succ_pos m) dc z e
  exact ⟨small.open_source,small.open_target,
    h.relatively_compact.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
    s,h.analytic.mono inter_subset_left,small.maps,small.proper,small.degree_two⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
