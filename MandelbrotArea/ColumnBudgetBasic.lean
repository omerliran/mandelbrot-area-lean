module

public import MandelbrotArea.CoreColumnGeo
public import MandelbrotArea.CoreColumnQuantity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Core patches and their hyperbolic area
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}

/-- The portion of the core charged by this ordered pair. -/
@[expose] public def Passage.patch (E : Passage S) : Set ℂ :=
  E.start.chart '' column E.near E.far

/-- Weighted area using the density from the covering projection. -/
@[expose] public def Layout.mass (S : Layout Idx) (U : Set ℂ) :=
  ∫ z in U, density S.proj z ^ 2

public theorem Side.reg (X : Side S) : AnalyticOnNhd ℂ X.chart (band 1) :=
  X.orient.project_reg S.cover

public theorem Side.metric (X : Side S) (m : z ∈ band 1) :
    density S.proj (X.chart z) * ‖deriv X.chart z‖ = bandDensity z :=
  X.orient.strip_metric S.cover S.domain m

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
