module

public import MandelbrotArea.SheetMatchBasic

/-!
# Common target neighborhoods from the two projected endpoints
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y X' Y' : Side S} {r : ℝ}
  {G Q R : ℂ → ℂ} {τ : C(I,ℂ)}

private theorem projected_ends (h : CapWitness (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r)
    (Q ⁻¹' S.pool k r) (τ 0) (τ 1) G X Y r τ) :
    Q (τ 0) ∈ S.pool i r ∧ Q (τ 1) ∈ S.pool k r := by
  obtain ⟨γ,η,ρ,v,c,_⟩ := h
  exact ⟨c.first.start ▸ c.first.inside 0, c.last.start ▸ c.last.inside 0⟩

public theorem FullClass.common (a : FullClass Q G X Y r τ) (b : FullClass Q R X' Y' r τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (q : r ≤ 1/2) :
    ∃ i k, CapWitness (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) (Q ⁻¹' S.pool k r)
      (τ 0) (τ 1) G X Y r τ ∧
      CapWitness (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) (Q ⁻¹' S.pool k r)
      (τ 0) (τ 1) R X' Y' r τ := by
  obtain ⟨i,k,_,_,h⟩ := a.caps
  obtain ⟨i',k',_,_,l⟩ := b.caps
  have p := S.pool_disjoint d q
  have u := projected_ends h
  have v := projected_ends l
  have e : i' = i := by
    by_contra n
    exact disjoint_left.mp (p n) v.1 u.1
  have f : k' = k := by
    by_contra n
    exact disjoint_left.mp (p n) v.2 u.2
  rw [e, f] at l
  exact ⟨i,k,h,l⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
