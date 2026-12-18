module

public import MandelbrotArea.RadialSumLogPostMotion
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
# A uniform majorant for all periods in the deformation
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

namespace Post

@[expose] public def scaled (j : ℕ) (c : ℂ) := ((4:ℂ)^(j+1+1))⁻¹ * Gap.test j c

public lemma scaled_admissible (j : ℕ) : Test.Admissible (scaled j) := by
  intro U d
  constructor
  · intro w h
    have a := mem_ball_zero_iff.mp h
    have t := (pole_analytic (chart_ne d a).symm).comp (analyticChart U a)
    exact (analyticAt_const.fun_mul (t.fun_pow _)).differentiableAt.differentiableWithinAt
  intro w h
  have v := (Cubic.reciprocal_schur d).bound _ h
  rw [scaled,Gap.test,pole,zero_sub,inv_neg,norm_mul,norm_inv,norm_pow,
    norm_pow,norm_neg,norm_inv,Complex.norm_ofNat,← inv_pow,← mul_pow]
  apply pow_le_one₀ (by positivity)
  rwa [Cubic.reciprocal,norm_inv,norm_mul,Complex.norm_ofNat,mul_inv] at v

public theorem entry_identity (t : 1 < period U) (j i : ℕ) :
    Test.entry (scaled j) U i = ((4:ℂ)^(j+1+1))⁻¹ * Test.entry (Gap.test j) U i := by
  have a := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have b : AnalyticAt ℂ (Test.rate (Gap.test j) U) 0 :=
    (((pole_analytic (chart_ne t (by simp : ‖(0:ℂ)‖ < 1)).symm).comp a).fun_pow _).fun_mul a.deriv
  have h : Test.rate (scaled j) U = fun w ↦ ((4:ℂ)^(j+1+1))⁻¹ * Test.rate (Gap.test j) U w := by
    funext w
    rw [Test.rate,Test.rate,scaled,mul_assoc]
  rw [Test.entry,h,Reversion.scale b,Test.entry,mul_div_assoc]

public theorem entry_area (t : 1 < period U) (j i : ℕ) :
    π * ‖Test.entry (scaled j) U i‖^2 ≤ volume.real U.val := by
  apply le_trans _ (Test.piece_bound (scaled_admissible j) t (i+1))
  exact Finset.single_le_sum (f:=fun k ↦ π * ‖Test.entry (scaled j) U k‖^2)
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self i))

public theorem channel_bound (t : 1 < period U) (j i : ℕ) :
    ‖Test.entry (Gap.test j) U i‖ ≤ 4^(j+1+1) := by
  have h := (entry_area t j i).trans (measureReal_mono (component_sub U) Interior.finite_M)
  have q : 0 ≤ F 1 := by
    simp only [F,Damped.series,one_pow,mul_one]
    exact tsum_nonneg weight_nn
  rw [area_endpoint] at h
  have b : ‖Test.entry (scaled j) U i‖ ≤ 1 := by
    nlinarith [le_of_mul_le_mul_left h Real.pi_pos]
  rwa [entry_identity t,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,
    inv_mul_le_iff₀ (by positivity),mul_one] at b

public theorem order_bound (h : 1 < period U) (t : 0 < k) (d : m ≤ 1) :
    ‖coeff (model m U) k‖ ≤ 4^(period U*k+1-m) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [Nat.succ_eq_add_one]
  have p : 1 < period U*(i+1) := by nlinarith
  let j := period U*(i+1)-1-m
  have e : period U*(i+1) = m+j+1 := by unfold j; omega
  rw [model_coeff h e,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rw [show period U * (i+1)+1-m = j+1+1 by unfold j; omega]
  exact channel_bound h _ _

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
