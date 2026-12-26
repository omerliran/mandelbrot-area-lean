module

public import MandelbrotArea.ByEndsBasic

/-!
# Transferring capped paths along an aligned lift of the inclusion
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {B D : Layout Idx} {W Z : Side B} {A C : Side D} {r ε : ℝ}
  {α : Idx → ℝ} {F : ℂ → ℂ} {τ : C(I,ℂ)}

public theorem ThinEnds.at_sides [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (u : Aligned F ε W A) (v : Aligned F ε Z C)
    (t : AtSides W Z r τ) (p : 0 < r) (q : r ≤ 1) : AtSides A C (r+ε) τ := by
  obtain ⟨i,j,l,m,k⟩ := t
  refine ⟨i,j,(u.label h a i).mp l,(v.label h a j).mp m,?_⟩
  rw [h.marks,h.same i,h.same j] at k
  exact k.change (h.pool i p q) (h.pool j p q) a.analytic.continuousOn a.into
    (u.low a.into r) (v.low a.into r) (fun z hz => a.over z hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
