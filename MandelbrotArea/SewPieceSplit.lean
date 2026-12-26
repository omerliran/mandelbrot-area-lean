module

public import MandelbrotArea.SewPieceBasic

/-!
# Splitting a capped physical segment at a forgotten contact
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β τ : ℝ}

public theorem CutPiece.split (d : CutPiece K M D L α τ a y)
    (g : CutPiece K M D L τ β y b) (r : CutPiece K M D L α β a b) (h : y ∉ K)
    (cL : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) (e : K ⊆ M) :
    Same K (r.path cL f p e) (splice (d.path cL f p e) (g.path cL f p e)
      (d.one.trans g.zero.symm)) := by
  have left := d.caps cL f p e
  have right := g.caps cL f p e
  exact left.split_at_cap right (r.caps cL f p e) h
    (leafArc_split cL d.left.time.1 d.le g.le g.right.time.2 r.miss
      (left.finish.symm.trans right.start))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
