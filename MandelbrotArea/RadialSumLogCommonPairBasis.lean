module

public import MandelbrotArea.RadialSumLogCommonDivergence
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
# A rational trace formula for products at a common return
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

open Polynomial Post.Laurent

@[expose] public def binomial (j q : ℕ) :=
  (TracePair.Offset.binomial j 0).comp (C (q:ℚ) * X + C (j:ℚ))

public theorem polynomial_binomial (j q n : ℕ) :
    (binomial j q).eval (n:ℚ) = ((q*n+2*j+1).choose j:ℚ) := by
  rw [binomial,eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_C,
    ← Nat.cast_mul,← Nat.cast_add,TracePair.Offset.binomial_eq j (Nat.zero_le _)]
  congr 2
  omega

@[expose] public def unitMoment (i : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range (i+1),
    (i.stirlingSecond k:ℂ) * k.factorial * z^k / (1-z)^(k+1)

@[expose] public def evaluate (P : ℚ[X]) (z : ℂ) :=
  ∑ i ∈ P.support, (P.coeff i:ℂ) * unitMoment i z

public theorem eval_rational (P : ℚ[X]) (h : z ∈ Q) :
    evaluate P z ∈ Q := by
  apply Q.sum_mem
  intro i _
  exact Q.mul_mem (q_iff.mpr ⟨_,rfl⟩)
    (Q.sum_mem fun _ _ ↦ Q.div_mem
      (Q.mul_mem (Q.mul_mem (q_nat _) (q_nat _)) (Q.pow_mem h _))
      (Q.pow_mem (Q.sub_mem Q.one_mem h) _))

public theorem summation (P : ℚ[X]) (b : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((P.eval (n:ℚ):ℚ):ℂ) * z^n) (evaluate P z) := by
  have a (i : ℕ) (_ : i ∈ P.support) :=
    (hasSum_pow_mul_geometric_of_norm_lt_one i b).mul_left (P.coeff i:ℂ)
  refine (hasSum_sum a).congr_fun fun n ↦ ?_
  rw [eval_eq_sum,Polynomial.sum_def,Rat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_assoc]

public lemma rational_conj (h : z ∈ Q) : conj z = z := by
  obtain ⟨r,rfl⟩ := q_iff.mp h
  exact map_ratCast (starRingEnd ℂ) r

public lemma aggregate_conj (j n m : ℕ) :
    conj (aggregate j n m) = aggregate j n m := rational_conj (filtered_rational _ _ _)

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
