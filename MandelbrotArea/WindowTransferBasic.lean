module

public import MandelbrotArea.SimpleDichotomy
public import MandelbrotArea.UniformizeRiemann
public import MandelbrotArea.TargetChart
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# The root counts and disk coordinates of a finite return window
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

/-- All the interior roots with multiplicity, for an arbitrary window. -/
@[expose] public def inside (D : Set ℂ) (P : ℂ[X]) : Multiset ℂ :=
  P.roots.filter (· ∈ D)

/-- Pseudohyperbolic distance, used only for arguments in the open unit disk. -/
@[expose] public def sep (z w : ℂ) : ℝ :=
  ‖(z-w)/(1-conj w * z)‖

/-- Chart radii chosen for a product with at most N factors. -/
@[expose] public def level (N : ℕ) : ℝ :=
  1 - 1 / (2*((N:ℝ)+1))

/-- An initial itinerary has nonzero intermediate orbit points and
none of the marked points other than the final one coincide. -/
@[expose] public def Marked (m : ℕ) (x : ℂ) : Prop :=
  (∀ i < m, critical i x ≠ 0) ∧
  ∀ i j : ℕ, i < j → j ≤ m → critical i x ≠ critical j x

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
