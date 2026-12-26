module

public import MandelbrotArea.TipLiftMain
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
# Changing the seams of a capped path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ τ α β ξ : C(I,ℂ)} {a b s t : I}

/-- The affine path of times from a to b. -/
@[expose] public def timePart (a b : I) : Path a b where
  toFun t := ⟨AffineMap.lineMap a.val b.val t.val,
    (convex_Icc (0:ℝ) 1).lineMap_mem a.property b.property t.property⟩
  continuous_toFun := by
    exact Continuous.subtype_mk (continuous_const.lineMap continuous_const continuous_subtype_val) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- A path restricted to any ordered pair of times, including
a point or an interval taken in reverse. -/
@[expose] public def pathPart (τ : C(I,ℂ)) (a b : I) : C(I,ℂ) :=
  τ.comp (timePart a b).toContinuousMap

/-- The two seams are taken to the prescribed times a and b. -/
@[expose] public def capClock (a b : I) : Path (0:I) 1 :=
  ((timePart 0 a).trans (timePart a b)).trans (timePart b 1)

public theorem pathPart_zero (τ : C(I,ℂ)) (a b : I) : pathPart τ a b 0 = τ a :=
  congrArg τ (timePart a b).source
public theorem pathPart_one (τ : C(I,ℂ)) (a b : I) : pathPart τ a b 1 = τ b :=
  congrArg τ (timePart a b).target

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
