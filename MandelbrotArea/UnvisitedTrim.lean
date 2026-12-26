module

public import MandelbrotArea.UnvisitedBasic

/-!
# Restoring the final connector of a stopped prefix
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {K M N : Set ℂ}
  {L : ℝ → ℂ} {α τ β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {e : K ⊆ M} {γ : C(I,ℂ)}

public theorem ActiveSpan.with_last
    (d : ActiveSpan f p cL e α τ a b γ) (w : Connector f p cL τ β b)
    (k : M.Finite) (n : b ∉ K) :
    ∃ q : CutPiece K M D L α β a b, Same K (q.path cL f p e) γ := by
  have c := w.cut k e n
  have q := d.piece.append c
  exact ⟨q, (d.piece.unchanged c q n (w.contract k e n c)).trans d.same⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
