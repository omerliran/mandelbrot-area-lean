module

public import MandelbrotArea.LowTipsLine

/-!
# Straightening a compact middle between two low tips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {v w : C(I,ℂ)}

/-- A continuous square whose two end edges stay in their respective
low bands gives a path in the space of admissible middles. -/
public theorem low_square (F : I × I → ℂ) (t : Continuous F)
    (a : ∀ u, F (0,u) = v u) (b : ∀ u, F (1,u) = w u)
    (l : ∀ u, F (u,0) ∈ X.lowBand r) (h : ∀ u, F (u,1) ∈ Y.lowBand r)
    (m : ∀ q, F q ∈ disk) : JoinedIn {v | LowTips X Y r v} v w := by
  let A : C(I × I,ℂ) := ⟨F,t⟩
  have s : A.curry 0 = v := ContinuousMap.ext a
  have e : A.curry 1 = w := ContinuousMap.ext b
  exact ⟨⟨A.curry,s,e⟩, fun u => ⟨l u, h u, fun t => m (u,t)⟩⟩

/-- Interpolation to the chord fixes both tips throughout. -/
public theorem LowTips.line (h : LowTips X Y r v) :
    JoinedIn {v | LowTips X Y r v} v (tipChord (v 0) (v 1)) := by
  refine low_square (fun q => tipLine (v q.2) (tipLine (v 0) (v 1) q.2) q.1)
    (tipLine_cont (v.continuous.comp continuous_snd)
      (tipLine_cont continuous_const continuous_const continuous_snd) continuous_fst)
    (fun u => tipLine_zero _ _) (fun u => tipLine_one _ _) ?_ ?_ ?_
  · intro u
    simpa only [tipLine_zero, tipLine_self] using h.left
  · intro u
    simpa only [tipLine_one, tipLine_self] using h.right
  · exact fun q => tipLine_in (h.inside q.2) (tipLine_in (h.inside 0) (h.inside 1) q.2) q.1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
