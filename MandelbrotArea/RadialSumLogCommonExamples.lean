module

public import MandelbrotArea.RadialSumLogCommonArithmetic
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
# The first two complete endpoint moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

public lemma empty (j : ℕ) : aggregate j 0 0 = 0 := by simp [aggregate]
public lemma first (j : ℕ) : aggregate j 1 1 = 0 := by simp [aggregate]

public lemma second : aggregate 1 2 2 = 1/2 := by
  have a := aggregate_eq (dvd_refl (1+1)) 1
  rw [Nat.cast_one] at a
  change aggregate 1 2 2 = (1+1:ℂ) * coeff (Gap.combined 1) (1+1) / (1+1:ℂ) at a
  rw [a,Post.wall]
  norm_num [Nat.choose]

public theorem reciprocal :
    HasSum (fun p ↦ change 0 p 1) (-(1/2:ℂ)) := by
  have e := boundary 0
  norm_num [formula,tail,Finset.sum_range_succ,empty,first] at e
  exact e

public theorem square :
    HasSum (fun p ↦ change 1 p 1) (-(5/4:ℂ)) := by
  have e := boundary 1
  norm_num [formula,tail,Finset.sum_range_succ,empty,first,second] at e
  exact e

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
