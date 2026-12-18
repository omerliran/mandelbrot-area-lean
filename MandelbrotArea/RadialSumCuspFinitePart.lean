module

public import MandelbrotArea.RadialSumCuspSubtract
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
# The finite part of the arithmetic resolvent after subtracting its square-root pole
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

@[expose] public def singular (q : ℕ) (b : ℝ) :=
  Real.sqrt ((amp q)^3/8)*constant q / Real.sqrt (level q-b)

public lemma singular_path (t : 0 < q) (h : y ∈ Ioo 0 1) :
    singular q (path q y) = constant q * Real.sqrt y / (1-y) := by
  have a := a_pos t
  have b := h.1
  have d := sub_pos.mpr h.2
  have e : level q-path q y = ((amp q)^3/8) * ((1-y)^2/y) := by
    rw [path];ring
  rw [singular,e,Real.sqrt_mul (by positivity),Real.sqrt_div (sq_nonneg (1-y)),
    Real.sqrt_sq d.le]
  have p : 0 < Real.sqrt ((amp q)^3/8) := by positivity
  have i : 0 < Real.sqrt y := by positivity
  field_simp

@[expose] public def free (q : ℕ) (y : ℝ) :=
  6*π*y/(1+y) - constant q * Real.sqrt y * (1-Real.sqrt y)/((1+Real.sqrt y)*(1+y))

public theorem free_eq (t : q.Prime) (h : y ∈ Ioo 0 1) :
    2*(baseKernel q (Inner.cauchy (path q y))).re - singular q (path q y) = free q y := by
  rw [evaluate t h,singular_path t.pos h,free,constant]
  have a := a_pos t.pos
  have b := h.1
  have c := Real.sqrt_pos.mpr h.1
  have d := sub_pos.mpr h.2
  have e := sub_pos.mpr (pow_lt_one₀ b.le h.2 (by decide : (2:ℕ) ≠ 0))
  field_simp
  have i := Real.sq_sqrt h.1.le
  generalize Real.sqrt y = r at i ⊢
  rw [←i]
  ring

public theorem free_limit (q : ℕ) : Tendsto (free q) (𝓝[<] 1) (𝓝 (3*π)) := by
  have a : ContinuousAt (free q) 1 := by
    unfold free
    fun_prop (disch:=norm_num)
  have b : free q 1 = 3*π := by simp [free];ring
  rw [←b]
  exact a.continuousWithinAt

public theorem base_finite (t : q.Prime) :
    Tendsto (fun b : ℝ ↦ 2*(baseKernel q (Inner.cauchy b)).re - singular q b)
      (𝓝[<] (level q)) (𝓝 (3*π)) := by
  refine ((free_limit q).comp (inverse_tendsto t.pos)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b h
  rw [comp_apply,←free_eq t (inverse_inside t.pos h),back t.pos h]

public lemma transform_real (t : 0 < q) (x : ℝ) :
    (↑(Deform.transform q x).re:ℂ) = Deform.transform q x := by
  apply Complex.conj_eq_iff_re.mp
  have v : Jump.reflect (fun y ↦ ((x:ℂ)-y)⁻¹) = fun y ↦ ((x:ℂ)-y)⁻¹ := by
    funext y
    simp [Jump.reflect]
  have h : conj (Deform.radius q) = Deform.radius q := by rw [Deform.radius,Complex.conj_ofReal]
  rw [Deform.transform,Deform.test,map_mul,map_mul,map_div₀,map_pow,map_pow,
    map_natCast,Complex.conj_ofReal,map_ofNat,Complex.conj_tsum]
  refine congrArg (_ * ·) (tsum_congr fun n ↦ ?_)
  rw [channelAt]
  split
  · rw [Jump.reflected_moment _ (radius_inside t),v,h]
  exact map_zero _

public theorem finite_part (t : q.Prime) :
    Tendsto (fun b : ℝ ↦ Deform.transform q b - (singular q b:ℂ))
      (𝓝[<] (level q)) (𝓝 (↑(regularTerm q 1+3*π):ℂ)) := by
  have a := (Complex.continuous_ofReal.tendsto _).comp ((subtract t).add (base_finite t))
  refine a.congr' (Eventually.of_forall fun b ↦ ?_)
  rw [comp_apply,sub_add_sub_cancel,Complex.ofReal_sub,transform_real t.pos]

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
