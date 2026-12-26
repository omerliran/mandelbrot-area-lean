module

public import MandelbrotArea.SewContactBasic

/-!
# Contact times and consecutive gaps within a connector
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β s₁ s₂ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)}

public theorem Connector.hits (u : Connector f p cL α β a) :
    let H := connectorHits M D L α β a
    IsCompact H ∧ IsLeast H α ∧ β ∈ H := by
  have hits : IsCompact {s : ℝ | DiskHit M D L s a} := by
    simpa using (f.layer.mono p).compact_hits (singleton_subset_iff.mpr u.left.mark)
      (finite_singleton a) cL
  exact ⟨isCompact_Icc.inter_right hits.isClosed,
    ⟨⟨left_mem_Icc.mpr u.le, u.left⟩, fun _ h => h.1.1⟩,
    right_mem_Icc.mpr u.le, u.right⟩

public theorem Connector.gap (u : Connector f p cL α β a) (k : M.Finite)
    (l : s₁ ∈ connectorHits M D L α β a) (r : s₂ ∈ connectorHits M D L α β a)
    (b : s₁ < s₂) (v : Disjoint (connectorHits M D L α β a) (Ioo s₁ s₂)) :
    DiskGap M D L s₁ s₂ a a := by
  refine ⟨l.2, r.2, b, ?_⟩
  intro t ht z hz point
  have bound : t ∈ Icc α β := ⟨l.1.1.trans ht.1.le, ht.2.le.trans r.1.2⟩
  have hit : DiskHit M D L t z := ⟨u.left.ordered u.right bound, hz, point⟩
  exact disjoint_left.mp v ⟨bound, (u.mark k bound hit) ▸ hit⟩ ht

end MandelbrotArea.Periods.Renorm.Coverage.Surface
