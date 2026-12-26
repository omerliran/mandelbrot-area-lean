module

public import MandelbrotArea.RayFoldBasic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Continuity from a proper map and an exterior formula

For a closed test set, push a closed representative of its relative
preimage through the proper map. On the closed exterior, use the
continuous formula there. Both tests are relative to the same set A.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

public theorem continuous_from_cover {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : X → Y} {V A : Set Y} {f g : Y → Z}
    (cp : IsProperMap p) (o : IsOpen V) (v : V ⊆ range p)
    (h : ContinuousOn (f ∘ p) (p ⁻¹' A)) (t : Continuous g)
    (e : ∀ z ∈ A, z ∉ V → f z = g z) : ContinuousOn f A := by
  refine continuousOn_iff_isClosed.mpr fun T c => ?_
  obtain ⟨K,k,b⟩ := continuousOn_iff_isClosed.mp h T c
  refine ⟨p '' K ∪ (Vᶜ ∩ g ⁻¹' T),
    (cp.isClosedMap K k).union (o.isClosed_compl.inter (c.preimage t)),?_⟩
  ext y
  constructor
  · rintro ⟨m,a⟩
    refine ⟨?_,a⟩
    by_cases u : y ∈ V
    · obtain ⟨x,rfl⟩ := v u
      have z : x ∈ K ∩ p ⁻¹' A := b ▸ (show x ∈ (f ∘ p) ⁻¹' T ∩ p ⁻¹' A from ⟨m,a⟩)
      exact Or.inl ⟨x,z.1,rfl⟩
    exact Or.inr ⟨u,show g y ∈ T by rw [← e y a u]; exact m⟩
  rintro ⟨u,a⟩
  refine ⟨?_,a⟩
  rcases u with ⟨x,m,rfl⟩ | ⟨w,d⟩
  · have z : x ∈ (f ∘ p) ⁻¹' T ∩ p ⁻¹' A := by rw [b]; exact ⟨m,a⟩
    exact z.1
  rw [mem_preimage,e y a w]
  exact d

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
