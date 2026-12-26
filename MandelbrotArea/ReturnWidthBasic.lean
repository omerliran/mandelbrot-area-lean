module

public import MandelbrotArea.LowCollarMain
public import MandelbrotArea.AnalyticPieceMain
public import MandelbrotArea.FiniteExteriorSigns
public import MandelbrotArea.FiniteExteriorHoles
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quadratic roots over a target strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx Jdx : Type} {S : Layout Idx} {T : Layout Jdx} {K J U V : Set ℂ}
  {i : Idx} {j : Jdx} {x y z c : ℂ} {f g : ℂ → ℂ} {h p : ℝ}

/-- A root over an entire target strip with image in the source exterior. -/
public structure RootStrip (S : Layout Idx) (T : Layout Jdx) (c : ℂ) (j : Jdx)
    (g : ℂ → ℂ) : Prop where
  reg : AnalyticOnNhd ℂ g (band 1)
  into : MapsTo g (band 1) S.region
  over : ∀ z ∈ band 1, quad c (g z) = T.strip j z

public theorem RootStrip.neg (d : RootStrip S T c j g)
    (m : MapsTo (quad c) S.regionᶜ T.regionᶜ) :
    RootStrip S T c j (fun z => -g z) := by
  have e (z : ℂ) (w : z ∈ band 1) : quad c (-g z) = T.strip j z := by
    rw [← d.over _ w,quad,quad,neg_sq]
  exact ⟨d.reg.neg,fun z w => by
    by_contra h
    have a := m (show -g z ∈ S.regionᶜ from h)
    rw [e _ w] at a
    exact a (T.strip_in j w),e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
