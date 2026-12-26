module

public import MandelbrotArea.OpenCollarClear
public import MandelbrotArea.MarkedJoinSplice
public import MandelbrotArea.MarkedJoinSkipsBasic
public import MandelbrotArea.PrimaryLiftSame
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
# Caps at a single marked point in a chart disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y z : ℂ} {f g : ℂ → ℂ}
  {γ η ρ τ : C(I,ℂ)} {s t : I}

/-- A neighborhood with a specified chart at its only mark. -/
public structure CapChart (M U : Set ℂ) (x : ℂ) (g : ℂ → ℂ) : Prop where
  diskMap : DiskMap g U
  center : g 0 = x
  unique : ∀ z ∈ U, z ∈ M ↔ z = x

/-- A cap runs from its designated mark to an unmarked tip. -/
public structure OpenCap (M U : Set ℂ) (x : ℂ) (γ : C(I,ℂ)) : Prop where
  start : γ 0 = x
  inside : ∀ t, γ t ∈ U
  miss : ∀ t, t ≠ 0 → γ t ∉ M

/-- Straightening in the unit disk. Real division in Lean gives
value zero for the ratio at the origin. -/
@[expose] public def capDeform (γ : C(I,ℂ)) (q : I × I) : ℂ :=
  ((q.2.val / (max q.1 q.2).val : ℝ) : ℂ) * γ (max q.1 q.2)

/-- The radial cap in a given chart, as a function of its tip. -/
@[expose] public def capRay (g : ℂ → ℂ) (z : ℂ) (t : I) : ℂ :=
  g ((t.val:ℂ) * invFunOn g disk z)

/-- Reverse the direction of a path. -/
@[expose] public def backPath (γ : C(I,ℂ)) : C(I,ℂ) :=
  ⟨fun t => γ (unitInterval.symm t),γ.continuous.comp unitInterval.continuous_symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
