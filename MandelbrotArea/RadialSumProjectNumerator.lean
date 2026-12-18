module

public import MandelbrotArea.RadialSumProjectQuotient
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
# A rational function of the projected trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Polynomial

@[expose] public def form {R : Type} [CommRing R] (P : R[X]) (s : ℕ → R) :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    (∑ i ∈ Finset.Icc (j+1) P.natDegree, X^(i-(j+1)) * C (P.coeff i)) * C (s j)

public theorem form_eval (P : ℂ[X]) (s : ListSpace) (z : ℂ) :
    (form P s).eval z = numerator P s z := by
  have d : (difference P z).natDegree < P.natDegree+1 := by
    rw [difference,natDegree_divByMonic _ (monic_X_sub_C _)]
    omega
  rw [form,eval_finsetSum,numerator,evaluate_eq]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' (difference P z) d,_root_.map_sum,
    LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X,Module.End.mul_apply,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,shift_power,Nat.zero_add,
    eval_mul,eval_C,eval_finsetSum,difference,coeff_divByMonic_X_sub_C]
  simp only [eval_mul,eval_pow,eval_X,eval_C]

public lemma analytic_eval (P : ℂ[X]) (a : ℂ) :
    AnalyticAt ℂ (fun z ↦ P.eval (a+z)) 0 := by
  simp only [eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ (fun i _ ↦
    analyticAt_const.fun_mul ((analyticAt_const.fun_add analyticAt_id).fun_pow _))

public lemma analytic_numerator (P : ℂ[X]) (s : ListSpace) (a : ℂ) :
    AnalyticAt ℂ (fun z ↦ numerator P s (a+z)) 0 := by
  simp only [← form_eval]
  exact analytic_eval _ _

@[expose] public def deflate (P : ℂ[X]) (a : ℂ) :=
  P /ₘ (X-C a)^rootMultiplicity a P

public lemma inflate (P : ℂ[X]) (a : ℂ) :
    (X-C a)^rootMultiplicity a P * deflate P a = P :=
  pow_mul_divByMonic_rootMultiplicity_eq _ _

public lemma nonsingular {P : ℂ[X]} (e : P ≠ 0) (a : ℂ) : (deflate P a).eval a ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero a e

@[expose] public def germ (P : ℂ[X]) (s : ListSpace) (a z : ℂ) :=
  numerator P s (a+z) / (deflate P a).eval (a+z)

public lemma analytic_germ {P : ℂ[X]} (e : P ≠ 0) (s : ListSpace) (a : ℂ) :
    AnalyticAt ℂ (germ P s a) 0 :=
  (analytic_numerator _ _ _).fun_div (analytic_eval _ _) (by rw [add_zero]; exact nonsingular e a)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
