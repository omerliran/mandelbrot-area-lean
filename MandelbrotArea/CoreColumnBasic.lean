module

public import MandelbrotArea.CorePassageDirection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Open regions over opposite intervals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}

/-- Coordinates of an opposite interval on the logarithmic scale. -/
@[expose] public def abscissa (p : ℝ) := Real.log p / π
@[expose] public def baseSpan (p q : ℝ) := Ioo (abscissa p) (abscissa q)

/-- An open vertical interval above the middle line for each abscissa. -/
@[expose] public def above (V : Set ℝ) (h : ℝ → ℝ) :=
  {z : ℂ | z.re ∈ V ∧ z.im ∈ Ioo (1/2) (1/2 + h z.re)}

/-- Height chosen to give strict rank inequalities along the entire span. -/
@[expose] public def roof (p q x : ℝ) :=
  (Real.exp (π*x) + p*q*Real.exp (-(π*x))) / (2*π*(p+q))

@[expose] public def column (p q : ℝ) := above (baseSpan p q) (roof p q)

/-- Angle above the vertical in the exponential chart. -/
@[expose] public def tilt (z : ℂ) := π * (z.im - 1/2)

public theorem abscissa_exp (x : ℝ) : abscissa (Real.exp (π*x)) = x := by
  rw [abscissa,Real.log_exp,mul_div_cancel_left₀ _ Real.pi_ne_zero]

public theorem exp_abscissa (h : 0 < p) : Real.exp (π*abscissa p) = p := by
  rw [abscissa,mul_div_cancel₀ _ Real.pi_ne_zero,Real.exp_log h]

public theorem span_length (i : 0 < p) (j : 0 < q) :
    reach p q = abscissa q - abscissa p := by
  rw [reach,Real.log_div j.ne' i.ne',sub_div,abscissa,abscissa]

public theorem roof_cont (p q : ℝ) : Continuous (roof p q) := by
  unfold roof
  fun_prop

public theorem roof_pos (i : 0 < p) (j : 0 < q) (x : ℝ) : 0 < roof p q x := by
  unfold roof
  positivity

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
