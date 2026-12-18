module

public import MandelbrotArea.RadialSumOffsetExpansion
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
# The exact eventual polynomial at every positive offset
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

open Polynomial

local notation "cf" => PowerSeries.coeff

@[expose] public def binomial (m i : ℕ) : ℚ[X] :=
  C ((m.factorial:ℚ)⁻¹) *
    ∏ j ∈ Finset.range m, (X + C (2-i+j:ℚ))

public theorem binomial_eq (m : ℕ) (h : i ≤ n+1) :
    (binomial m i).eval (n:ℚ) = ((m+(n+1-i)).choose m:ℚ) := by
  rw [binomial,eval_mul,eval_C,eval_prod,inv_mul_eq_iff_eq_mul₀
    (show (m.factorial:ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _),
    Nat.add_comm m,← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_add,eval_X,eval_C,Nat.cast_add,Nat.cast_add,Nat.cast_sub h]
  push_cast
  ring

@[expose] public def model (m : ℕ) : ℚ[X] :=
  C ((-2*(m+1:ℕ):ℚ)⁻¹) * ∑ i ∈ Finset.range (2*(m+1)+1),
    C (num (m+1) i) * binomial m i

public lemma scaled_formula (m n : ℕ) :
    (-2:ℚ)*(m+1:ℕ)*normalized (m+1) n =
      ∑ i ∈ Finset.range (n+2), num (m+1) i * ((m+(n+1-i)).choose m:ℚ) := by
  have e := congrArg (cf (n+1)) (expand m)
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simpa only [num,series,PowerSeries.coeff_mk] using e

public theorem eventual (h : 2*(m+1) ≤ n+1) :
    (model m).eval (n:ℚ) = normalized (m+1) n := by
  rw [model,eval_mul,eval_C,inv_mul_eq_iff_eq_mul₀ (by norm_num; positivity),scaled_formula,
    eval_finsetSum]
  have t := Finset.sum_subset (f:=fun i ↦ num (m+1) i * ((m+(n+1-i)).choose m:ℚ))
    (Finset.range_mono (show 2*(m+1)+1 ≤ n+2 by omega))
    (fun i _ e ↦ by
      rw [Finset.mem_range] at e
      rw [num_zero (show 2*(m+1) < i by omega),zero_mul])
  rw [← t]
  refine Finset.sum_congr rfl fun i e ↦ ?_
  rw [Finset.mem_range] at e
  rw [eval_mul,eval_C,binomial_eq _ (by omega)]

public lemma origin (n : ℕ) :
    normalized 0 n = 1 / (2*(n+1:ℚ)) := by
  apply (Rat.castHom ℂ).injective
  change ((normalized 0 n:ℚ):ℂ) = _
  rw [normalized,Nat.add_zero,Rat.cast_mul,Project.input_eq,Project.channel_initial]
  change _ = ((1 / (2*(n+1:ℚ)):ℚ):ℂ)
  push_cast
  rw [pow_succ]
  field_simp

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
