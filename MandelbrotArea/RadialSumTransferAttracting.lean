module

public import MandelbrotArea.RadialSumTransferDifference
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
# Exact reduction of the first trace to the small fixed multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

variable (M : Motion n)

public lemma diagonal_zero (t : 0 < n) (e : 0 < m) :
    coeff (Forward.diagonal 0 n) m = 0 := by
  rw [show Forward.diagonal 0 n = fun c ↦ ∑ i ∈ Finset.range (2^n), entry 0 n i i c from rfl,
    LogMean.Post.Laurent.sum_coeff _ (fun i ↦ entry 0 n i i) (fun _ _ ↦ entry_analytic _ _ _ _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl|u
  · rw [Forward.central,coeff,iteratedDeriv_const,ite_eq_right e.ne',zero_div]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [above_zero u,Forward.zero]

public lemma inverse_zero (e : 0 < m) (v : 3*m < 2^n) :
    closed 1 n m = coeff (index M 0) m := by
  have y := value_diff M 0 m
  have b : coeff (Common.total M 0) m = 0 := by
    unfold Common.total
    simp [coeff,iteratedDeriv_const,e.ne']
  rw [b,mul_zero,zero_add,value_zero M,inverse_index M e v,Nat.cast_one] at y
  exact (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0)) y).symm

public lemma first_balance :
    (fun c ↦ localPart M 0 c + small M 1 c)
      =ᶠ[𝓝 0] fun c ↦ c^(2*n) * ((2 * Post.ratioAt M c)^(2*n) * (small M 1 c - 1)⁻¹) := by
  filter_upwards [(small_analytic M 1).continuousAt.eventually_ne
    (by rw [small_zero M];norm_num : small M 1 0 ≠ 1)] with c h
  have a : c^(2*n) * (2 * Post.ratioAt M c)^(2*n) = small M 1 c ^ 2 := by
    rw [←mul_pow,small,Post.mark,mul_left_comm c,mul_one,←pow_mul,mul_comm 2 n]
  have u : small M 0 c = 1 := by rw [small,mul_zero,pow_zero]
  have d := sub_ne_zero.mpr h
  rw [localPart,u,pole,←mul_assoc,a]
  field_simp
  ring

public theorem first (e : 0 < m) (v : 3*m < 2^n) (h : m < 2*n) :
    closed 1 n m = coeff (small M 1) m := by
  have y := coeff_congr (index_eq M (p:=0) (by positivity)) m
  rw [coeff_add (index_analytic M _) (local_analytic M _),diagonal_zero M.pos e] at y
  have a : AnalyticAt ℂ (fun c ↦ (2 * Post.ratioAt M c)^(2*n) * (small M 1 c - 1)⁻¹) 0 :=
    ((analyticAt_const.fun_mul (Post.ratio_analytic M)).fun_pow _).fun_mul
      (((small_analytic M _).fun_sub analyticAt_const).fun_inv (by rw [small_zero M]; norm_num))
  have b := coeff_congr (first_balance M) m
  rw [coeff_add (local_analytic M _) (small_analytic M _),coeff_shift a,
    ite_eq_right (Nat.not_le.mpr h)] at b
  rw [inverse_zero M e v]
  linear_combination y - b

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
