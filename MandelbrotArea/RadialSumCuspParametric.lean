module

public import MandelbrotArea.RadialSumCuspEvaluate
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
# Exact parametric singularity of the arithmetic resolvent
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public theorem kernel_limit (t : q.Prime) :
    Tendsto (fun x : ℝ ↦ (baseKernel q (Inner.cauchy (↑(level q*x^2):ℂ))).re / total q x)
      (𝓝[<] 1) (𝓝 π) := by
  have y := (tendsto_const_nhds (x:=π)).add ((deficit_limit t).div_atTop (total_limit t))
  rw [add_zero] at y
  refine y.congr' ?_
  filter_upwards [left,(total_limit t).eventually_gt_atTop 0] with x h e
  rw [normalize t h,add_div,mul_div_cancel_right₀ _ e.ne']

public theorem cardioid_limit (t : q.Prime) :
    Tendsto (fun b : ℝ ↦ (Deform.transform q b).re / (baseKernel q (Inner.cauchy b)).re)
      (𝓝[<] (level q)) (𝓝 2) := by
  have y := (relative t).div (kernel_limit t) Real.pi_ne_zero
  rw [mul_div_cancel_right₀ _ Real.pi_ne_zero] at y
  have a := level_pos t.pos
  have h : ∀ᶠ b : ℝ in 𝓝[<] (level q), b ∈ Ioo 0 (level q) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds a)] with x u v
    exact ⟨v,u⟩
  have e : Tendsto (fun b : ℝ ↦ Real.sqrt (b / level q)) (𝓝[<] (level q)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have d : ContinuousAt (fun b : ℝ ↦ Real.sqrt (b / level q)) (level q) := by fun_prop
      simpa [ContinuousWithinAt,div_self a.ne'] using d.continuousWithinAt (s:=Iio (level q))
    filter_upwards [h] with b l
    exact (Real.sqrt_lt_sqrt (div_nonneg l.1.le a.le)
      ((div_lt_one a).mpr l.2)).trans_eq Real.sqrt_one
  refine (y.comp e).congr' ?_
  filter_upwards [h,((total_limit t).comp e).eventually_gt_atTop 0] with b l u
  simp only [comp_apply] at u ⊢
  rw [Pi.div_apply,Real.sq_sqrt (div_nonneg l.1.le a.le),mul_div_cancel₀ _ a.ne',div_div_div_cancel_right₀ u.ne']

public lemma path_tendsto (t : 0 < q) :
    Tendsto (path q) (𝓝[<] 1) (𝓝[<] (level q)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have d : ContinuousAt (path q) 1 := by unfold path;fun_prop (disch:=norm_num)
    simpa [ContinuousWithinAt,path] using d.continuousWithinAt (s:=Iio 1)
  filter_upwards [left] with y h
  have := a_pos t
  have := h.1
  have := sub_pos.mpr h.2
  exact sub_lt_self _ (by positivity)

@[expose] public def constant (q : ℕ) := π/amp q * ((1-amp q)*(2-amp q))

public theorem path_kernel (t : q.Prime) :
    Tendsto (fun y ↦ (1-y)*(baseKernel q (Inner.cauchy (path q y))).re)
      (𝓝[<] 1) (𝓝 (constant q / 2)) := by
  let f := fun y : ℝ ↦ π*y/amp q * ((1-y)*2+(y-amp q)*(2*y-amp q)/(1+y))
  have a : ContinuousAt f 1 := by unfold f;fun_prop (disch:=norm_num)
  have b : f 1 = constant q / 2 := by rw [constant];unfold f;ring
  rw [←b]
  refine (a.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  · filter_upwards [left] with y h
    rw [evaluate t h,show 1-y^2 = (1-y)*(1+y) by ring]
    have u := sub_pos.mpr h.2
    have v := h.1
    unfold f
    field_simp

public theorem parametric (t : q.Prime) :
    Tendsto (fun y ↦ (1-y)*(Deform.transform q (path q y)).re)
      (𝓝[<] 1) (𝓝 (constant q)) := by
  have a := (path_kernel t).mul ((cardioid_limit t).comp (path_tendsto t.pos))
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  have h : 0 < constant q / 2 := by
    have := a_pos t.pos
    have := sub_pos.mpr (a_lt t)
    have : 0 < 2-amp q := by linarith [a_lt t]
    unfold constant
    positivity
  refine a.congr' ?_
  filter_upwards [(path_kernel t).eventually_const_lt h] with y e
  have u := (mul_ne_zero_iff.mp e.ne').2
  simp only [comp_apply]
  rw [mul_assoc,mul_div_cancel₀ _ u]

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
