module

public import MandelbrotArea.SewTrimBasic

/-!
# Single-gap spans and adjacent physical pieces
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β τ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)}

public theorem ActiveSpan.single (g : DiskGap M D L α β a b) (i : K ⊆ M) :
    ActiveSpan f p cL i α β a b (g.path cL f p) := by
  have d : CutPiece K M D L α β a b :=
    ⟨g.left, g.right, g.lt.le, fun s hs v => g.closed_miss (f.layer.mono p) cL s hs (i v)⟩
  refine ⟨d, g.lt, fun s hs z hz => g.clear s hs z (i hz), ?_⟩
  rw [← d.at_gap (e := i) (p := p) g p]
  exact d.clear.refl

public theorem CutPiece.append (d : CutPiece K M D L α τ a y)
    (q : CutPiece K M D L τ β y b) : CutPiece K M D L α β a b := by
  refine ⟨d.left, q.right, d.le.trans q.le, ?_⟩
  intro s hs
  rcases le_total s τ with t | t
  · exact d.miss s ⟨hs.1, t⟩
  exact q.miss s ⟨t, hs.2⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
