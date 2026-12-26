module

public import MandelbrotArea.WindowLengthLimit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Full-height rectangles with a strict radial buffer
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
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}

namespace Passage

/-- Allow an enlargement past the unit buffers. -/
@[expose] public def wide (E : Passage S) (x : ℝ) : Prop :=
  4 * E.near < Real.exp (π*x) ∧ 4 * Real.exp (π*x) < E.far

@[expose] public def padded (E : Passage S) :=
  {z : ℂ | z ∈ band 1 ∧ E.wide z.re}

@[expose] public def rectangle (E : Passage S) :=
  {z : ℂ | z ∈ band 1 ∧ z.re ∈ E.middle}

/-- The two distinguished ranks exceed every other one. There is no
restriction on the order of these two ranks. -/
@[expose] public def top (E : Passage S) (z : ℂ) : Prop :=
  ∀ Y : Side S, Y ≠ E.start → Y ≠ E.finish →
    Y.rank z < E.start.rank z ∧ Y.rank z < E.finish.rank z

public theorem rectangle_sub (E : Passage S) : E.rectangle ⊆ E.padded :=
  fun _ m => ⟨m.1,buffered m.2⟩

public theorem sides_ne (E : Passage S) : E.start ≠ E.finish :=
  fun e => E.different (congrArg Side.arc e)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
