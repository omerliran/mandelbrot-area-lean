module

public import MandelbrotArea.CommonReturnCenter
public import MandelbrotArea.CommonReturnTrailDisk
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
# Finite pullback disks and their last marked paths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

/-- Keep the orbit in Y through and including time i. -/
@[expose] public def cut (m : ℕ) (x : ℂ) (Y : Set ℂ) (i : ℕ) : Set ℂ :=
  {z | ∀ j ≤ i, (normalized m x)^[j] z ∈ Y}

/-- A disk in the source that contains its pullback. -/
public structure Inner (m : ℕ) (x : ℂ) (E V Y : Set ℂ) : Prop where
  degree : QuadraticLike (normalized m x) E V
  disk : Round Y
  sub : Y ⊆ E
  nest : E ∩ (normalized m x) ⁻¹' Y ⊆ Y

/-- The first value outside Y has index d. -/
public structure FirstOut (m : ℕ) (x : ℂ) (Y : Set ℂ) (d : ℕ) : Prop where
  before : ∀ j < d, (mark m j).eval x ∈ Y
  out : (mark m d).eval x ∉ Y

/-- Use the deepest cut that still contains the first marked value. -/
@[expose] public def terminal (m : ℕ) (x : ℂ) (Y : Set ℂ) (d : ℕ) :=
  cut m x Y (d-2)

/-- All weak charts at this parameter fail to carry the longer itinerary. -/
@[expose] public def Stops (b : Sizes) (m n J : ℕ) (x : ℂ) : Prop :=
  ∀ ψ φ, Weak b m n x ψ φ → Exits m n J x ψ

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
