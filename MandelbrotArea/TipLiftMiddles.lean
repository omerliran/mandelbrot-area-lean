module

public import MandelbrotArea.TipLiftBasic

/-!
# A square in the physical exterior between the two compact middles
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i j : Idx} {X Y X' Y' : Side S}
  {r : ℝ} {τ : C(I,ℂ)}

public theorem CapWitness.middles [Fintype Idx]
    (a : CapWitness S.marks (S.pool i r) (S.pool j r) (S.chart i 0) (S.chart j 0)
      S.proj X Y r τ)
    (b : CapWitness S.marks (S.pool i r) (S.pool j r) (S.chart i 0) (S.chart j 0)
      S.proj X' Y' r τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) :
    ∃ η ξ v w F, LowTips X Y r v ∧ LowTips X' Y' r w ∧
      (∀ t, η t = S.proj (v t)) ∧ (∀ t, ξ t = S.proj (w t)) ∧
      TipSquare S.region (S.pool i r) (S.pool j r) η ξ F := by
  obtain ⟨_,η,_,v,h,l,e,c⟩ := a
  obtain ⟨_,ξ,_,w,k,m,f,g⟩ := b
  have u : r ≤ 1 := q.trans (half_le_self zero_le_one)
  obtain ⟨_,z⟩ := h.cut k (S.pool_open i p u) (S.pool_open j p u) (c.symm.trans g)
  obtain ⟨F,o⟩ := z.pool (fun t => (e t).symm ▸ S.cover.into (l.inside t))
    (fun t => (f t).symm ▸ S.cover.into (m.inside t)) d p q
  exact ⟨η,ξ,v,w,F,l,m,e,f,o⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
