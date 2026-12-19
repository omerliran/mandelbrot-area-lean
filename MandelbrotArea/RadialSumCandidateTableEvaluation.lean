module

public import MandelbrotArea.RadialSumCandidateTableCore
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Products and coefficient bounds at a point of the disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

namespace Valid

variable (v : Valid E)
include v

public lemma sum (z : ℂ) (xs ys : List α) :
    eval E z (zip xs ys) = eval E z xs + eval E z ys := by
  induction xs generalizing ys with
  | nil => simp [zip,eval]
  | cons a xs ih =>
    cases ys with
    | nil => simp [zip,eval]
    | cons b ys =>
      rw [zip,eval,eval,eval,v.add_eq,ih]
      ring

public lemma scale (z : ℂ) (a : α) (xs : List α) :
    eval E z (xs.map (times a)) = E a * eval E z xs := by
  induction xs with
  | nil => simp [eval]
  | cons b xs ih =>
    rw [List.map_cons,eval,eval,ih,v.mul_eq]
    ring

public lemma prod (z : ℂ) (xs ys : List α) :
    eval E z (conv xs ys) = eval E z xs * eval E z ys := by
  induction xs with
  | nil => simp [conv,eval]
  | cons a xs ih =>
    rw [conv,v.sum,v.scale,eval,v.nil_eq,ih,eval]
    ring

public lemma disk (p : ‖z‖ ≤ 1) : Valid (eval E z) := by
  refine ⟨rfl,v.sum z,v.prod z,?_⟩
  intro xs
  change ‖eval E z xs‖ ≤ ((xs.map Ops.weight).sum:ℝ)
  induction xs with
  | nil => simp [eval]
  | cons a xs ih =>
    rw [eval,List.map_cons,List.sum_cons,Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add (v.bound a) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) p).trans ih

end Valid

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
