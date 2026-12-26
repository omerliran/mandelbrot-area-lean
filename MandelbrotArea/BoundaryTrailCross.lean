module

public import MandelbrotArea.BoundaryTrailBasic
import MandelbrotArea.BoundaryTrailInner
import MandelbrotArea.CommonReturnPull
import MandelbrotArea.ReturnFrameOrbit

/-!
# Central components of intersecting return disks

A pullback containing zero stays in the central component once it is
connected and stays in each of the two disks. For two weak frames the
second inclusion follows from the component description of its source.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n : ℕ} {D E V Y : Set ℂ} {x : ℂ} {ψ φ g f : ℂ → ℂ} {b : Sizes}

/-- Test the pullback inclusion on connected sets through zero. -/
private theorem inner_component (q : QuadraticLike (normalized m x) E V)
    (v : dyn x m ≠ 0) (a : Round D) (h : Round Y) (sub : D ⊆ E)
    (z : 0 ∈ D) (y : 0 ∈ Y)
    (p : (mark m 1).eval x ∈ connectedComponentIn (D ∩ Y) 0)
    (nest : ∀ W : Set ℂ, 0 ∈ W → IsPreconnected W → W ⊆ E →
      MapsTo (normalized m x) W (D ∩ Y) → W ⊆ D ∩ Y) :
    Inner m x E V (connectedComponentIn (D ∩ Y) 0) := by
  let C := connectedComponentIn (D ∩ Y) 0
  have bc : C ⊆ D ∩ Y := connectedComponentIn_subset _ _
  have ce : C ⊆ E := (bc.trans inter_subset_left).trans sub
  have cv : C ⊆ V := (ce.trans subset_closure).trans q.inside
  have bound : Bornology.IsBounded E := q.relatively_compact.isBounded.subset subset_closure
  obtain ⟨α,da⟩ := a
  obtain ⟨β,dh⟩ := h
  obtain ⟨χ,dc,_⟩ := intersect_disk da dh (bound.subset sub) z y
  refine ⟨q,⟨χ,dc⟩,ce,?_⟩
  have value : normalized m x 0 ∈ C := by
    simpa only [mark_next v,mark_zero,eval_zero] using p
  obtain ⟨δ,dd,_⟩ := pull_disk q dc cv (bound.subset ce) value
  have con : IsPreconnected (E ∩ (normalized m x) ⁻¹' C) := Round.connected ⟨δ,dd⟩
  have zero : (0:ℂ) ∈ E ∩ (normalized m x) ⁻¹' C := ⟨q.critical_mem,value⟩
  exact con.subset_connectedComponentIn zero
    (nest _ zero con inter_subset_left (fun _ t ↦ bc t.2))

/-- Intersecting inner disks preserves nesting on the central component
whenever the component still contains the critical value. -/
public theorem Inner.inter (a : Inner m x E V D) (h : Inner m x E V Y)
    (v : dyn x m ≠ 0) (z : 0 ∈ D) (y : 0 ∈ Y)
    (p : (mark m 1).eval x ∈ connectedComponentIn (D ∩ Y) 0) :
    Inner m x E V (connectedComponentIn (D ∩ Y) 0) := by
  refine inner_component a.degree v a.disk h.disk a.sub z y p ?_
  intro W _ _ i r w t
  exact ⟨a.nest ⟨i t,(r t).1⟩,h.nest ⟨i t,(r t).2⟩⟩

/-- Two weak frames share an inner disk when their central overlap
contains the critical value. -/
public theorem Weak.cross (h : Weak b m n x ψ φ) (g' : Weak b m n x g f)
    (p : (mark m 1).eval x ∈ connectedComponentIn ((ψ '' disk) ∩ (g '' disk)) 0) :
    Inner m x (ψ '' disk) (φ '' disk) (connectedComponentIn ((ψ '' disk) ∩ (g '' disk)) 0) := by
  refine inner_component h.normal_degree h.base.ne ⟨ψ,h.base.source⟩ ⟨g,g'.base.source⟩
    Subset.rfl h.base.lift.critical_mem g'.base.lift.critical_mem p ?_
  intro W z con i r
  refine subset_inter i ?_
  have cont := continuousOn_univ.mp (normalized_analytic m x).continuousOn
  rw [g'.base.lift.component cont]
  exact con.subset_connectedComponentIn z
    (fun _ t ↦ image_mono b.small_disk (g'.collar (r t).2))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
