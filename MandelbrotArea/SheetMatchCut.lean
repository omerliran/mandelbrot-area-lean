module

public import MandelbrotArea.SheetMatchBasic

/-!
# Cutting a homotopy in the plane with all inverse marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y X' Y' : Side S}
  {r : ℝ} {G Q R : ℂ → ℂ} {τ : C(I,ℂ)}

public theorem CapWitness.full_cut (u : Continuous Q)
    (a : CapWitness (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) (Q ⁻¹' S.pool k r)
      (τ 0) (τ 1) G X Y r τ)
    (b : CapWitness (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) (Q ⁻¹' S.pool k r)
      (τ 0) (τ 1) R X' Y' r τ) (p : 0 < r) (q : r ≤ 1/2) :
    ∃ η ξ v w F, LowTips X Y r v ∧ LowTips X' Y' r w ∧
      (∀ t, η t = G (v t)) ∧ (∀ t, ξ t = R (w t)) ∧
      TipSquare (Q ⁻¹' S.marks)ᶜ (Q ⁻¹' S.pool i r) (Q ⁻¹' S.pool k r) η ξ F := by
  obtain ⟨_,η,_,v,h,l,e,c⟩ := a
  obtain ⟨_,ξ,_,w,j,m,f,d⟩ := b
  have open_pool (z : Idx) : IsOpen (Q ⁻¹' S.pool z r) :=
    (S.pool_open z p (q.trans (half_le_self zero_le_one))).preimage u
  obtain ⟨F,t⟩ := h.cut j (open_pool i) (open_pool k) (c.symm.trans d)
  exact ⟨η,ξ,v,w,F,l,m,e,f,t⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
