module

public import MandelbrotArea.RailSelectionMain
public import MandelbrotArea.SurgeryAreaFactor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Jacobian of a pair of real coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}
  {U' W' K' : Set ℝ} {R : Set (ℝ × ℝ)}
  {F H : ℂ → ℂ} {z w : ℂ}
open scoped ENNReal
variable {D Z Y₀ : Set ℂ} {f : ℂ → ℂ}

/-- The two real coordinates of two intersecting verticals, using a
single-valued transition f on the overlap. -/
@[expose] public def railCoordinates (f : ℂ → ℂ) (z : ℂ) :=
  xy (z.re,(f z).re)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
