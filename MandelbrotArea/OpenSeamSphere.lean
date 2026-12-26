module

public import MandelbrotArea.OpenSeamBasic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal imaginary parts at antipodal boundary points
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

public theorem seam_antipodal (g : ℂ → ℂ) (c : ContinuousOn g (closedBall 0 1)) :
    ∃ z ∈ sphere (0 : ℂ) 1, (g z).im = (g (-z)).im := by
  have s := isPreconnected_sphere (by simp : 1 < Module.rank ℝ ℂ) 0 1
  have n : MapsTo (fun z : ℂ ↦ -z) (sphere 0 1) (sphere 0 1) := by
    intro z h
    simpa only [mem_sphere,dist_zero_right,norm_neg] using h
  have a : (1 : ℂ) ∈ sphere 0 1 := by simp
  have b : (-1 : ℂ) ∈ sphere 0 1 := n a
  have d : ContinuousOn (fun z ↦ (g z).im) (sphere 0 1) :=
    Complex.continuous_im.comp_continuousOn (c.mono sphere_subset_closedBall)
  have e : ContinuousOn (fun z ↦ (g (-z)).im) (sphere 0 1) :=
    d.comp continuous_neg.continuousOn n
  rcases le_total (g 1).im (g (-1)).im with h | h
  · exact s.intermediate_value₂ a b d e h (by simpa only [neg_neg] using h)
  exact s.intermediate_value₂ b a d e (by simpa only [neg_neg] using h) h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
