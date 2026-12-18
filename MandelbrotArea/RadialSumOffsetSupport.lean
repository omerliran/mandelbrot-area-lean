module

public import MandelbrotArea.RadialSumOffsetSwitch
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
# Bounding the degree after clearing the unique denominator
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

local notation "cf" => PowerSeries.coeff

@[expose] public def Limited (n : ℕ) (P : First) := ∀ j, n < j → cf j P = 0

namespace Limited
variable {P Q : First}

public lemma zero (n : ℕ) : Limited n 0 := fun _ _ ↦ map_zero _

public lemma one : Limited 0 1 := by
  intro j e
  rw [PowerSeries.coeff_one,ite_eq_right (ne_of_gt e)]

public lemma mono (h : Limited n P) (t : n ≤ m) : Limited m P :=
  fun j l ↦ h j (t.trans_lt l)

public lemma mul (h : Limited n P) (t : Limited m Q) : Limited (n+m) (P*Q) := by
  intro j l
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun i y ↦ ?_
  rw [Finset.mem_antidiagonal] at y
  by_cases e : n < i.1
  · rw [h _ e,zero_mul]
  rw [t _ (by omega),mul_zero]

public lemma sub (h : Limited n P) (t : Limited n Q) : Limited n (P-Q) := by
  intro j l
  rw [map_sub,h j l,t j l,sub_zero]

public lemma sum (s : Finset ℕ) (u : ℕ → First) (h : ∀ i ∈ s, Limited n (u i)) :
    Limited n (∑ i ∈ s, u i) := by
  intro j l
  rw [map_sum]
  exact Finset.sum_eq_zero fun i h' ↦ h i h' j l

public lemma scale (h : Limited n P) (m : ℕ) : Limited n ((m:First)*P) := by
  intro j l
  rw [PowerSeries.coeff_natCast_mul,h j l,mul_zero]

public lemma pow (n : ℕ) : Limited n ((1-PowerSeries.X)^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
    rw [pow_succ]
    apply ih.mul
    intro j h
    rw [map_sub,PowerSeries.coeff_X,PowerSeries.coeff_one,ite_eq_right (by omega),
      ite_eq_right (by omega),sub_zero]

public lemma row (m : ℕ) : Limited (m+1) (rowSeries m) := by
  intro j l
  rw [rowSeries,PowerSeries.coeff_rescale,sparse l,mul_zero]

end Limited

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
