module

public import MandelbrotArea.FoldedRoomMain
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
# A round annulus testing the outer radius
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
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}
  {D : Set ℂ}
  {R : ℝ} {J : ℂ → ℂ}

/-- A round annulus of fixed height one in the period-one chart. -/
@[expose] public def roundTurn (R : ℝ) (z : ℂ) := (R:ℂ) / wind z

public theorem roundTurn_reg (R : ℝ) : AnalyticOnNhd ℂ (roundTurn R) (band 1) :=
  fun z _ => analyticAt_const.div (wind_reg z) (Complex.exp_ne_zero _)

public theorem roundTurn_step (R : ℝ) (z : ℂ) :
    roundTurn R (z+1) = roundTurn R z := by
  have e : wind (z+1) = wind z := by simpa using wind_add z 1
  rw [roundTurn,roundTurn,e]

public theorem roundTurn_norm (v₀ : 0 < R) (z : ℂ) :
    ‖roundTurn R z‖ = R / Real.exp (2*π*z.im) := by
  rw [roundTurn,norm_div,Complex.norm_real,Real.norm_of_nonneg v₀.le,wind_norm]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
