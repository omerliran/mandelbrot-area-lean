module

public import MandelbrotArea.ColumnBudgetFinite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic positions and the buffered middle of a passage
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
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}

/-- Logarithmic position of a disk point relative to one end. -/
@[expose] public def Side.place (X : Side S) := channel X.left X.right

@[expose] public def Side.ready (X : Side S) (z : ℂ) : Prop :=
  z ∈ band 1 ∧ X.wins (X.lift z) ∧ X.rank (X.lift z) < 0

@[expose] public def Layout.frame (S : Layout Idx) (i : Idx) (s : ℝ) :=
  Ico s (s + S.width i)

namespace Passage

@[expose] public def lo (E : Passage S) := abscissa E.near
@[expose] public def hi (E : Passage S) := abscissa E.far
@[expose] public def base (E : Passage S) := Ioo E.lo E.hi
@[expose] public def middle (E : Passage S) := Ioo (E.lo+1) (E.hi-1)

public theorem span_log (E : Passage S) : E.span = E.hi - E.lo :=
  span_length E.data.near_pos (E.data.near_pos.trans E.data.far)

public theorem sorted (E : Passage S) : E.lo < E.hi :=
  div_lt_div_of_pos_right (Real.log_lt_log E.data.near_pos E.data.far) Real.pi_pos

public theorem middle_sub (E : Passage S) : E.middle ⊆ E.base :=
  Ioo_subset_Ioo (by linarith) (by linarith)

public theorem long_of_mem (m : x ∈ E.middle) : 2 < E.span := by
  rw [span_log]
  change E.lo+1 < x ∧ x < E.hi-1 at m
  linarith only [m.1,m.2]

end Passage

public theorem Side.placed (X : Side S) (a : z ∈ band 1) : X.place (X.lift z) = z :=
  X.orient.inverse.2 a

public theorem Side.ready_core (m : X.ready z) : X.chart z ∈ S.core := by
  rw [X.cover m.1]
  exact Side.in_core (X.into m.1) m.2.1 m.2.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
