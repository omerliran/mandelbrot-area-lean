module

public import MandelbrotArea.VisitChangeBasic

/-!
# Compactness of the times spent on other components
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {U Y : Set ℂ}
  {L : ℝ → ℂ} {α β : ℝ}

public theorem times_others (q₀ : PuncturedLayout B U P)
    (w₀ : ∀ z ∈ Y, ∀ᶠ w in 𝓝 z, P w ∉ B.region → w ∈ Y)
    (c : ContinuousOn L (Icc α β)) (e : MapsTo L (Icc α β) disk) :
    IsCompact (timesOn L (B.others P Y) α β) := by
  have sub : timesOn L (B.others P Y) α β ⊆ Icc α β := inter_subset_left
  refine isCompact_Icc.of_isClosed_subset (closure_subset_iff_isClosed.mp ?_) sub
  intro t h
  have i := closure_minimal sub isClosed_Icc h
  have near : L t ∈ closure (B.others P Y) :=
    ((c t i).mono sub).mem_closure h (fun _ v => v.2)
  have freq := mem_closure_iff_frequently.mp near
  refine ⟨i,e i,?_,?_⟩
  · intro r
    have p := (q₀.proj.analytic _ (e i)).continuousAt
    obtain ⟨w,v,u⟩ := (freq.and_eventually (p.eventually (B.domain.eventually_mem r))).exists
    exact v.2.1 u
  · intro r
    obtain ⟨w,v,u⟩ := (freq.and_eventually (w₀ _ r)).exists
    exact v.2.2 (u v.2.1)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
