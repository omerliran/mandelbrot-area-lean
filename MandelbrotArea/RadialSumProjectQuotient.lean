module

public import MandelbrotArea.RadialSumProjectSolve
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
# Algebraic resolvent identities for polynomial recurrences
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
variable {P Q : ℂ[X]} {s : ListSpace}

@[expose] public def difference (P : ℂ[X]) (a : ℂ) := P /ₘ (X - C a)

public lemma difference_mul (P : ℂ[X]) (z : ℂ) :
    difference P z * (X - C z) = P - C (P.eval z) := by
  have e := modByMonic_add_div P (X-C z)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  rw [difference,mul_comm,eq_sub_iff_add_eq,add_comm]
  exact e

public lemma difference_product (P Q : ℂ[X]) (z : ℂ) :
    difference (P*Q) z = difference P z * Q + C (P.eval z) * difference Q z := by
  apply mul_right_cancel₀ (X_sub_C_ne_zero z)
  rw [difference_mul,add_mul,mul_right_comm _ Q,mul_assoc (C (P.eval z)),
    difference_mul,difference_mul,eval_mul,_root_.map_mul]
  ring

public lemma difference_power (a z : ℂ) (m : ℕ) :
    difference ((X-C a)^m) (a+z) =
      ∑ j ∈ Finset.range m, C (z^(m-1-j)) * (X-C a)^j := by
  apply mul_right_cancel₀ (X_sub_C_ne_zero (a+z))
  rw [difference_mul,eval_pow,eval_sub,eval_X,eval_C,add_sub_cancel_left,_root_.map_pow]
  have d := geom_sum₂_mul (X-C a) (C z) m
  rw [show X-C a-C z = X-C (a+z) by rw [_root_.map_add]; ring,
    ← Finset.sum_congr (s₁:=Finset.range m) rfl (fun j _ ↦
      show C (z^(m-1-j))*(X-C a)^j = (X-C a)^j*C z^(m-1-j) by rw [_root_.map_pow,mul_comm])] at d
  exact d.symm

@[expose] public def numerator (P : ℂ[X]) (s : ListSpace) (z : ℂ) :=
  evaluate (difference P z) s

public lemma numerator_mul (h : recurs s Q) (P : ℂ[X]) (z : ℂ) :
    numerator (P*Q) s z = P.eval z * numerator Q s z := by
  rw [numerator,numerator,evaluate_eq,evaluate_eq,difference_product,_root_.map_add,
    _root_.map_mul,_root_.map_mul,LinearMap.add_apply,Module.End.mul_apply,h,map_zero,
    zero_add,Module.End.mul_apply,aeval_C,Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul]

public lemma numerator_power (a z : ℂ) (s : ListSpace) (m : ℕ) :
    numerator ((X-C a)^m) s (a+z) =
      ∑ i ∈ Finset.range m, z^(m-1-i) * translated a s i := by
  rw [numerator,evaluate_eq,difference_power,_root_.map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_mul,aeval_C,Module.End.mul_apply,Module.algebraMap_end_apply,
    Pi.smul_apply,smul_eq_mul,_root_.map_pow]
  rfl

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
