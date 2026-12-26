module

public import MandelbrotArea.UnvisitedBasic

/-!
# Matching two capped paths across a common forgotten mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {D : ℂ → Set ℂ} {K M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L L' : ℝ → ℂ} {α β τ α' β' : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)} {e : K ⊆ M}

public theorem CutPiece.match_split {τ' : ℝ}
    (u : CutPiece K M D L α τ a y) (g : CutPiece K M D L τ β y b)
    (r : CutPiece K M D L α β a b)
    (u' : CutPiece K M D L' α' τ' a y) (g' : CutPiece K M D L' τ' β' y b)
    (r' : CutPiece K M D L' α' β' a b) (n : y ∉ K)
    (s : Same K (u.path cL f p e) (u'.path cL' f p e))
    (t : Same K (g.path cL f p e) (g'.path cL' f p e)) :
    Same K (r.path cL f p e) (r'.path cL' f p e) := by
  refine (u.split g r n cL f p e).trans (Same.trans ?_ (u'.split g' r' n cL' f p e).symm)
  exact s.splice t _ _ (by rwa [u.one])

end MandelbrotArea.Periods.Renorm.Coverage.Surface
