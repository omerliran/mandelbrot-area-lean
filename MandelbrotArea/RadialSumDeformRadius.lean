module

public import MandelbrotArea.RadialSumDeformLaurent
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
# The analytic area series across scaled multiplier charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Real (circleAverage)

@[expose] public def mass (p k : ℕ) :=
  ∑ U ∈ Collar.block p, centerTerm (central U) k

public lemma mass_nonneg (p k : ℕ) : 0 ≤ mass p k := by
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  unfold centerTerm
  positivity

public lemma mass_sum (p : ℕ) : HasSum (mass p) (area p) := by
  rw [Collar.area_block]
  exact hasSum_sum fun U _ ↦ Collar.area_sum U

@[expose] public def entry (p k : ℕ) (s : ℂ) := (mass p k:ℂ) * s^(p*k)

@[expose] public def periodValue (p : ℕ) (s : ℂ) := ∑' k, entry p k s

@[expose] public def total (s : ℂ) := ∑' p, periodValue p s

public lemma entry_bound (p k : ℕ) (h : ‖z‖ ≤ 1) : ‖entry p k z‖ ≤ mass p k := by
  rw [entry,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg _ _)]
  exact mul_le_of_le_one_right (mass_nonneg p k) (pow_le_one₀ (norm_nonneg z) h)

public lemma entry_sum (p : ℕ) (h : ‖z‖ ≤ 1) : HasSum (fun k ↦ entry p k z) (periodValue p z) :=
  (Summable.of_norm_bounded (mass_sum p).summable fun k ↦ entry_bound p k h).hasSum

public lemma period_bound (p : ℕ) (h : ‖z‖ ≤ 1) : ‖periodValue p z‖ ≤ area p :=
  (entry_sum p h).norm_le_of_bounded (mass_sum p) fun k ↦ entry_bound p k h

public lemma period_continuous (p : ℕ) : ContinuousOn (periodValue p) (closedBall 0 1) :=
  continuousOn_tsum (f:=entry p) (fun _ ↦ by unfold entry; fun_prop) (mass_sum p).summable
    (fun k _ e ↦ entry_bound p k (mem_closedBall_zero_iff.mp e))

public lemma period_holomorphic (p : ℕ) : DifferentiableOn ℂ (periodValue p) (ball 0 1) :=
  Complex.differentiableOn_tsum_of_summable_norm (F:=entry p) (mass_sum p).summable
    (fun _ ↦ by unfold entry; fun_prop) isOpen_ball (fun k _ e ↦
      entry_bound p k (mem_ball_zero_iff.mp e).le)

public lemma total_sum (h : ‖z‖ ≤ 1) : HasSum (fun p ↦ periodValue p z) (total z) :=
  (Summable.of_norm_bounded area_sum fun p ↦ period_bound p h).hasSum

public theorem continuous : ContinuousOn total (closedBall 0 1) :=
  continuousOn_tsum (f:=periodValue) period_continuous area_sum
    (fun p _ e ↦ period_bound p (mem_closedBall_zero_iff.mp e))

public theorem analytic : AnalyticOnNhd ℂ total (ball 0 1) :=
  (Complex.differentiableOn_tsum_of_summable_norm (F:=periodValue) area_sum period_holomorphic
    isOpen_ball (fun p _ e ↦ period_bound p (mem_ball_zero_iff.mp e).le)).analyticOnNhd isOpen_ball

public theorem period_one (p : ℕ) : periodValue p 1 = (area p:ℂ) := by
  refine (entry_sum p norm_one.le).unique ?_
  simpa only [entry,one_pow,mul_one] using Complex.hasSum_ofReal.mpr (mass_sum p)

public theorem total_one : total 1 = (volume.real Periods.attracting:ℂ) := by
  refine (total_sum norm_one.le).unique (Moving.attracting_integral.congr_fun fun p ↦ ?_)
  rw [period_one,Moving.integral_eq]

public theorem unweighted_total :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2 * total 1 := by
  rw [total_one]
  exact Moving.unweighted.unique (Moving.attracting_integral.mul_left (-2))

public lemma chart_coeff (U : ↑components) (k : ℕ) :
    coeff (extended U) k = Periods.coefficient (central U) k := by
  have d : (inverseBranch (central U)).g =ᶠ[𝓝 0] extended U :=
    mem_of_superset (ball_mem_nhds (0:ℂ) zero_lt_one) (fun _ hz ↦ (restrict U hz).symm)
  rw [coeff,Periods.coefficient,d.iteratedDeriv_eq k]

public lemma chart_series (U : ↑components) (t : Inside a) :
    HasSum (fun k ↦ (centerTerm (central U) k:ℂ) * argument a 1 ^ k)
      (circleAverage (fun z ↦ flux (extended U) (a*z)) 0 1) := by
  have v := (spectrum 0 (f:=extended U) (fun _ e ↦ at_circle U (mem_closedBall_zero_iff.mp e)) t
    (v:=1) norm_one).mul_left (π:ℂ)
  rw [form,← smul_eq_mul,← Real.circleAverage_fun_smul] at v
  simp only [pow_zero,div_one,inv_one,Nat.cast_zero,zero_mul,sub_zero,one_mul,smul_eq_mul] at v
  simp only [flux,mul_assoc]
  simp only [mul_assoc] at v
  refine v.congr_fun fun k ↦ ?_
  rw [energy,chart_coeff,Nat.cast_zero,sub_zero,mul_assoc (k:ℂ),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,centerTerm]
  push_cast
  ring

public theorem part_eq (p : ℕ) (t : Inside a) :
    part p (a^p) = periodValue p (argument a 1) := by
  have b := hasSum_sum (s:=Collar.block p) fun U _ ↦ chart_series U (t.pow p)
  refine b.unique ((entry_sum p (argument_inside t norm_one).2).congr_fun fun k ↦ ?_)
  have y := argument_pow a 1 p
  rw [one_pow] at y
  rw [entry,mass,Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [y,pow_mul]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
