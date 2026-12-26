module

public import MandelbrotArea.EndReversalBasic

/-!
# A peripheral representative inside a single chart at its starting end
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {τ : C(I,ℂ)}

public theorem ByEnds.small (h : ByEnds X Y τ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (k : Peripheral S.marks τ) :
    ∃ U x f γ, CapChart S.marks U x f ∧ Same S.marks τ γ ∧ ∀ t, γ t ∈ U := by
  obtain ⟨r,p,q,i,j,l,m,w⟩ := h
  obtain ⟨f,d⟩ := (Layout.cap_projection a l m p q).left
  have n : τ 0 ∈ S.pool i r := by
    rw [w.ends.1]
    exact S.island_pool i r (S.center_in i)
  have o := S.pool_open i p (q.le.trans (half_le_self zero_le_one))
  obtain ⟨γ,c,b⟩ := k _ (o.mem_nhds n)
  exact ⟨S.pool i r,S.chart i 0,f,γ,d,c,b⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
