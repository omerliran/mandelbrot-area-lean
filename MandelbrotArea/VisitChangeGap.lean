module

public import MandelbrotArea.VisitChangeBasic

/-!
# The gap preceding the first change of component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {α β : ℝ} {V H : Set ℝ}

public theorem time_gap (k : IsCompact V) (l : IsCompact H)
    (u₀ : V ⊆ Icc α β) (v₀ : H ⊆ Icc α β)
    (a₀ : α ∈ V) (b₀ : H.Nonempty) (d : Disjoint V H) :
    ∃ r ∈ V, ∃ t ∈ H, r < t ∧ ∀ s ∈ Ioo r t, s ∉ V ∪ H := by
  obtain ⟨t, ht, first⟩ := l.exists_isLeast b₀
  have cut : IsCompact (V ∩ Icc α t) := k.inter_right isClosed_Icc
  obtain ⟨r, ⟨hr, bounds⟩, last⟩ := cut.exists_isGreatest ⟨α, a₀, le_rfl, (v₀ ht).1⟩
  have ne : r ≠ t := fun e => disjoint_left.mp d hr (e.symm ▸ ht)
  refine ⟨r, hr, t, ht, lt_of_le_of_ne bounds.2 ne, ?_⟩
  rintro s hs (m | m)
  · exact hs.1.not_ge (last ⟨m, (u₀ m).1, hs.2.le⟩)
  · exact hs.2.not_ge (first m)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
