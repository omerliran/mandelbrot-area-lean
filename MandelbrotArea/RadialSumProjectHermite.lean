module

public import MandelbrotArea.RadialSumProjectConvolution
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
# Real selection with finite higher-order contact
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

variable {s : ListSpace} {P : ℂ[X]}

public theorem annihilate (h : (delta a ^ m) s = 0) (e : P.eval a = 0) :
    (aeval shift (P^m)) s = 0 := by
  obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot P a from e)
  rw [mul_comm,mul_pow,map_mul,map_pow _ (X-C a),Module.End.mul_apply,← delta,h,map_zero]

@[expose] public def hermite (m : ℕ) (P : ℂ[X]) := (1-(1-P)^m)^m

public theorem off (h : (delta a ^ m) s = 0) (e : P.eval a = 0) :
    aeval shift (hermite m P) s = 0 := by
  apply annihilate h
  rw [eval_sub,eval_pow,eval_sub,eval_one,e,sub_zero,one_pow,sub_self]

public theorem selected (h : (delta a ^ m) s = 0) (e : P.eval a = 1) :
    aeval shift (hermite m P) s = s := by
  have t := annihilate h (show (1-P).eval a = 0 by rw [eval_sub,eval_one,e,sub_self])
  have u : aeval shift (1-(1-P)^m) s = s := by
    rw [map_sub,map_one,LinearMap.sub_apply,Module.End.one_apply,t,sub_zero]
  rw [hermite,map_pow,Module.End.pow_apply]
  exact IsFixedPt.iterate u _

public lemma shift_power (s : ListSpace) (n j : ℕ) : (shift^n) s j = s (j+n) := by
  induction n generalizing j with
  | zero => rw [pow_zero,Module.End.one_apply,Nat.add_zero]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (shift^n) s (j+1) = _
    rw [ih,show j+1+n=j+n.succ by omega]

/-- This expression reads only through the polynomial degree. -/
@[expose] public def evaluate (P : ℂ[X]) (s : ListSpace) :=
  ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * s j

public theorem evaluate_eq (P : ℂ[X]) (s : ListSpace) :
    evaluate P s = aeval shift P s 0 := by
  conv_rhs => rw [as_sum_range_C_mul_X_pow P,map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul,aeval_C,map_pow,aeval_X,Module.End.mul_apply,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,shift_power,Nat.zero_add]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
