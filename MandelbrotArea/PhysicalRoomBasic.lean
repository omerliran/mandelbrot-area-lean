module

public import MandelbrotArea.DiskSystemApplication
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
# Physical separation relative to a central disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {d₀ α C R a₀ : ℝ}

/-- A separated quadratic-like return with a uniform Euclidean margin,
measured in units of the diameter of a physical central piece. -/
public structure Room (α C : ℝ) (m : ℕ) (x : ℂ) (K U V : Set ℂ) : Prop where
  base : ApartReturn m x U V
  keep : K ⊆ U
  inside : ball (0:ℂ) (α * Metric.diam K) ⊆ U
  outside : V ⊆ ball (0:ℂ) (C * Metric.diam K)
  gap : ∀ y ∈ closure U, ball y (α * Metric.diam K) ⊆ V

/-- A physical margin at a set, without any choice of charts. -/
@[expose] public def HasRoom (α C : ℝ) (m : ℕ) (x : ℂ) (K : Set ℂ) :=
  ∃ U V, Room α C m x K U V

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
