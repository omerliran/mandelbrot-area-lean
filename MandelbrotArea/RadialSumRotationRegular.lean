module

public import MandelbrotArea.RadialSumRotationOrthogonal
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
# Removing the pole of the main chart in the Laurent moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open LogMean.Common (boundary_ne)

@[expose] public def inverseMoment (j : ℕ) (x : ℂ) := x⁻¹^(j+2)

@[expose] public def invTrace (j p : ℕ) (z : ℂ) := ∑ U ∈ Collar.block p, LogMean.Common.value j U z

@[expose] public def shift (j p : ℕ) := if p = 1 then j+1 else 0

@[expose] public def regular (j p : ℕ) (z : ℂ) :=
  if p = 1 then ((2:ℂ)/(1-z/2))^(j+1) else invTrace j p z

public lemma invTrace_deriv (j p : ℕ) (t : ‖z‖ = 1) :
    HasDerivAt (invTrace j p)
      (-(j+1:ℂ) * ∑ U ∈ Collar.block p, deriv (extended U) z * inverseMoment j (extended U z)) z := by
  have y (U : ↑components) (_ : U ∈ Collar.block p) :
      HasDerivAt (LogMean.Common.value j U)
        (-(j+1:ℂ) * (deriv (extended U) z * inverseMoment j (extended U z))) z := by
    have d := point_ne U t
    refine (((at_circle U t.le).differentiableAt.hasDerivAt.fun_inv d).fun_pow (j+1)).congr_deriv ?_
    rw [Nat.cast_succ,Nat.add_sub_cancel,inverseMoment,pow_add]
    field_simp
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum y

public lemma main_block : Collar.block 1 = {Affine.first} := by
  ext U
  rw [Finset.mem_singleton,Collar.mem_block,Affine.only_first]

public lemma regular_near (j p : ℕ) (t : ‖z‖ = 1) :
    regular j p =ᶠ[𝓝 z] fun w ↦ w ^ shift j p * invTrace j p w := by
  by_cases h : p = 1
  · subst p
    filter_upwards [cardioid Affine.first_period t,continuousAt_id.eventually_ne (nonzero t)] with w e i
    have b : w ≠ 0 := i
    rw [regular,shift,invTrace,main_block,Finset.sum_singleton,LogMean.Common.value,e,ite_eq_left rfl,ite_eq_left rfl,
      ← mul_pow]
    congr 1
    rw [Interior.parameter,show w/2-w^2/4=w*(1-w/2)/2 by ring]
    rw [inv_div]
    field_simp
  filter_upwards with w
  simp [regular,shift,h]

public lemma invTrace_holomorphic (j : ℕ) (h : p ≠ 1) :
    AnalyticOnNhd ℂ (invTrace j p) (closedBall 0 1) := by
  intro z t
  have b := mem_closedBall_zero_iff.mp t
  refine Finset.analyticAt_fun_sum _ fun U e ↦ ?_
  have y := Collar.mem_block.mp e
  exact ((at_circle U b).fun_inv (boundary_ne (by have := period_pos U; omega) b)).fun_pow _

public theorem regular_holomorphic (j p : ℕ) :
    AnalyticOnNhd ℂ (regular j p) (closedBall 0 1) := by
  by_cases h : p = 1
  · intro z e
    have y := mem_closedBall_zero_iff.mp e
    have v : 1-z/2 ≠ 0 := by
      intro t
      have a := congrArg norm (sub_eq_zero.mp t)
      norm_num [norm_div] at a
      linarith
    unfold regular
    simp only [ite_eq_left h]
    exact (analyticAt_const.fun_div
      (analyticAt_const.fun_sub (analyticAt_id.div_const (c:=(2:ℂ)))) v).fun_pow _
  unfold regular
  simp only [ite_eq_right h]
  exact invTrace_holomorphic j h

public theorem regular_coeff (j k : ℕ) (h : 1 < p) :
    coeff (regular j p) k = LogMean.Common.row j p k := by
  have d (U : ↑components) (e : U ∈ Collar.block p) : AnalyticAt ℂ (LogMean.Common.value j U) 0 := by
    have a : 1 < period U := by rwa [Collar.mem_block.mp e]
    exact ((at_circle U (by simp : ‖(0:ℂ)‖ ≤ 1)).fun_inv (boundary_ne a (by simp))).fun_pow _
  unfold regular
  simp only [ite_eq_right h.ne']
  exact LogMean.Post.Laurent.sum_coeff _ (LogMean.Common.value j) d _

public lemma shift_derivative (j p : ℕ) (t : ‖z‖ = 1) :
    z * deriv (regular j p) z - shift j p * regular j p z =
      z ^ shift j p * (z * deriv (invTrace j p) z) := by
  have i := invTrace_deriv j p t
  have v := regular_near j p t
  rw [v.deriv_eq,v.self_of_nhds]
  rw [(((hasDerivAt_id' z).fun_pow (shift j p)).fun_mul
    i.differentiableAt.hasDerivAt).deriv]
  cases shift j p with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

public lemma norm_eq (j p : ℕ) (t : ‖z‖ = 1) (h : ‖a‖ = 1) :
    (a ^ shift j p * (z*deriv (regular j p) z - shift j p * regular j p z)) *
        conj (regular j p (a*z)) =
      (z*deriv (invTrace j p) z) * conj (invTrace j p (a*z)) := by
  have y : ‖a*z‖ = 1 := by rw [norm_mul,h,t,one_mul]
  have b : (a*z)^shift j p * conj ((a*z)^shift j p) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,y,one_pow,one_pow,Complex.ofReal_one]
  rw [shift_derivative j p t,((regular_near j p y).self_of_nhds),map_mul,← mul_assoc (a ^ shift j p),
    ← mul_pow,mul_mul_mul_comm,b,one_mul]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
