module

public import MandelbrotArea.TipLiftBasic

/-!
# The endpoints of a marked path determine the two physical labels
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i j : Idx} {X Y X' Y' : Side S}
  {r : ℝ} {τ : C(I,ℂ)}

public theorem Layout.label_center
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (e : S.chart i 0 = S.chart j 0) : i = j := by
  by_contra n
  exact disjoint_left.mp (d n) (S.center_in i) (e.symm ▸ S.center_in j)

public theorem AtSides.common (a : AtSides X Y r τ) (b : AtSides X' Y' r τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    ∃ i j, CapWitness S.marks (S.pool i r) (S.pool j r) (S.chart i 0) (S.chart j 0)
      S.proj X Y r τ ∧ CapWitness S.marks (S.pool i r) (S.pool j r)
      (S.chart i 0) (S.chart j 0) S.proj X' Y' r τ := by
  obtain ⟨i,j,_,_,h⟩ := a
  obtain ⟨i',j',_,_,k⟩ := b
  have l := Layout.label_center d (k.ends.1.symm.trans h.ends.1)
  have u := Layout.label_center d (k.ends.2.symm.trans h.ends.2)
  rw [l,u] at k
  exact ⟨i,j,h,k⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
