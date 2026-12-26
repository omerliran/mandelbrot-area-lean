module

public import MandelbrotArea.ExactTurnMain
public import MandelbrotArea.PerturbHarnack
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
# A uniform height deficit from the period ratio
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}

/-- A lift of a full strip into itself with vanishing lower height.
Only the real translation increment enters the mean calculation. -/
public structure LowShift (f : ℂ → ℂ) (p q : ℝ) : Prop where
  shift : StripShift f 1 p q
  into : MapsTo f (band 1) (band 1)
  low : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo f (band δ) (band ε)

public theorem LowShift.difference (d : LowShift f p q) :
    StripShift (fun z => z - f z) 1 p (p-q) := by
  refine ⟨d.shift.pos,fun z h => analyticAt_id.sub (d.shift.reg z h),fun z h => ?_⟩
  rw [d.shift.step z h,Complex.ofReal_sub]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
