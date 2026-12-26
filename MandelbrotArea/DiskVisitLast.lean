module

public import MandelbrotArea.DiskVisitBasic

/-!
# The last contact with a specified disk on a closed time interval
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ} {α β : ℝ}

public theorem DiskLayer.last_at (d : DiskLayer M D) (cL : ContinuousOn L (Icc 0 1))
    (r : α ≤ β) (t : DiskHit M D L α a) :
    ∃ α₁, α₁ ∈ Icc α β ∧ DiskHit M D L α₁ a ∧
      ∀ t ∈ Ioc α₁ β, ¬ DiskHit M D L t a := by
  have hits : IsCompact {s : ℝ | DiskHit M D L s a} := by
    simpa using d.compact_hits (singleton_subset_iff.mpr t.mark) (finite_singleton a) cL
  have times : IsCompact (Icc α β ∩ {s : ℝ | DiskHit M D L s a}) :=
    isCompact_Icc.inter_right hits.isClosed
  obtain ⟨s, ⟨bound, hit⟩, last⟩ := times.exists_isGreatest ⟨α, left_mem_Icc.mpr r, t⟩
  refine ⟨s, bound, hit, ?_⟩
  intro u hu v
  exact hu.1.not_ge (last ⟨⟨bound.1.trans hu.1.le, hu.2⟩, v⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
