module

public import MandelbrotArea.RadialSumOffsetBoundary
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
# Closed boundary values at the Catalan singularity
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

public lemma cast_boundary (m : ℕ) (y : ℝ)
    (h : HasSum (fun n ↦ (diagonal m n:ℝ) * scale (1/2) ^ n) y) :
    HasSum (fun n ↦ allPairs n (2*n+m) * (1/2:ℂ)^n) (y:ℂ) := by
  refine (Complex.hasSum_ofReal.mpr h).congr_fun fun n ↦ ?_
  have e := series_eq_pair m n (1/2)
  rw [show 2*arg (1/2) = 1/2 by norm_num [arg]] at e
  rw [← e,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ratCast]
  congr 2
  norm_num [arg,scale]

public theorem endpoint :
    HasSum (fun n ↦ allPairs n (2*n) * (1/2:ℂ)^n) (1-(Real.log 2:ℂ)) := by
  have t := cast_boundary 0 _ first_boundary
  rw [firstValue,show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,scale] at t
  norm_num at t
  simpa [sub_eq_add_neg] using t

public theorem adjacent_endpoint :
    HasSum (fun n ↦ allPairs n (2*n+1) * (1/2:ℂ)^n) (1/4-(Real.log 2:ℂ)) := by
  have t := cast_boundary 1 _ next_boundary
  rw [nextValue,show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,scale] at t
  norm_num at t
  simpa [sub_eq_add_neg] using t

public lemma relation (n : ℕ) :
    allPairs n (2*n+1) =
      (if n=0 then 1/4 else 0) - (2*n+1:ℂ)*allPairs n (2*n) := by
  have t (m : ℕ) : (diagonal m n:ℂ) = (2:ℂ)^n * allPairs n (2*n+m) := by
    rw [diagonal,Rat.cast_mul,Rat.cast_pow,Project.data_eq]
    push_cast
    rfl
  have a := t 0
  have b := t 1
  rw [Nat.add_zero,diagonal_zero] at a
  rw [diagonal_one] at b
  apply mul_left_cancel₀ (show (2:ℂ)^n ≠ 0 from pow_ne_zero n two_ne_zero)
  rw [← b,mul_sub,mul_left_comm _ (2*n+1:ℂ),← a]
  push_cast
  split_ifs with e
  · subst n; norm_num
  have d := number n
  field_simp
  linear_combination adjacent n

public theorem weighted_endpoint :
    HasSum (fun n : ℕ ↦ (n+1:ℂ)*allPairs n (2*n) * (1/2:ℂ)^n) (1/2:ℂ) := by
  have y := hasSum_ite_eq (0:ℕ) (1/4:ℂ)
  have v := ((endpoint.sub adjacent_endpoint).add y).div_const 2
  convert v.congr_fun (g:=fun n : ℕ ↦ (n+1:ℂ)*allPairs n (2*n) * (1/2:ℂ)^n) (fun n ↦ ?_) using 1
  · ring
  rw [relation]
  split_ifs with h
  · subst n; ring
  ring

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
