module

public import MandelbrotArea.HullRailsBasic

/-!
# A compact connector between the stopped ends of two rails
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {J : Set ℝ}
  {a b u v : ℝ} {G : ℂ → ℂ} {T : Set ℂ}

public theorem Flanks.join (h : Flanks E G J T a b u v) :
    ∃ W ⊆ T, IsCompact W ∧ IsPreconnected W ∧
      E.rise G a u ∈ W ∧ E.rise G b v ∈ W := by
  obtain ⟨γ,m⟩ := h.roof.joinedIn _ h.arriveLeft _ h.arriveRight
  exact ⟨range γ,range_subset_iff.mpr m,isCompact_range γ.continuous,
    isPreconnected_range γ.continuous,γ.source_mem_range,γ.target_mem_range⟩

public theorem Flanks.ends (h : Flanks E G J T a b u v) :
    E.foot G a ∈ E.rails G a b u v ∧ E.foot G b ∈ E.rails G a b u v :=
  ⟨.inl ⟨0,left_mem_Icc.mpr h.first.1.le,rfl⟩,
    .inr ⟨0,left_mem_Icc.mpr h.last.1.le,rfl⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
