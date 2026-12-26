module

public import MandelbrotArea.PunctureBasic

/-!
# Lifts on the plane and restriction to a fixed trace
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {x y : ℂ} {K U Z : Set ℂ} {P g : ℂ → ℂ}

public theorem Projection.plane (q : Projection U P) (o : IsOpen U)
    (c : Continuous g) (k : ∀ z, g z ∈ U)
    (m : y ∈ disk) (e : P y = g x) :
    ∃ G, LiftsOn P univ g G ∧ G x = y := by
  let _ : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have s : IsSimplyConnected (univ : Set ℂ) := by
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨G,d,i,h,r⟩ := q.cont_lift o isOpen_univ s c.continuousOn
    (fun z _ => k z) (mem_univ x) m e
  exact ⟨G,⟨d,i,h⟩,r⟩

public theorem Projection.fix_trace (q : Projection U P) (o : IsOpen U)
    (c : Continuous g) (k : ∀ z ∉ Z, g z ∈ U)
    (d : Envelope.Avoid K Z) (w : x ∈ K) (m : y ∈ disk) (e : P y = g x) :
    ∃ G, LiftsOn P K g G ∧ G x = y := by
  obtain ⟨F,h,j,n,_⟩ := d
  have r : EqOn (g ∘ F) g K := fun z i => congrArg g (j z i)
  obtain ⟨G,l,b⟩ := q.plane o (c.comp h) (fun z => k _ (n z)) m
    (e.trans (r w).symm)
  exact ⟨G,(l.mono (subset_univ K)).congr r,b⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
