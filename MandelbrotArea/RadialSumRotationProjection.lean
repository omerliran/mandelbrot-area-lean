module

public import MandelbrotArea.RadialSumRotationAxis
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
# The area of each period from every rotational average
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

open Product
open Real (circleAverage)

@[expose] public def slice (p : ℕ) (a : ℂ) (F : ℂ → ℂ) (w : ℂ) :=
  ∑ U ∈ Collar.block p, ∑ V ∈ Collar.block p, particle F w U (extended V (a*w))

@[expose] public def mean (p : ℕ) (F : ℂ → ℂ) (a : ℂ) := circleAverage (slice p a F) 0 1

@[expose] public def kernel (p d : ℕ) (F : ℂ → ℂ) := RadialSum.average d (mean p F)

@[expose] public def contribution (F : ℂ → ℂ) (v : ℕ × ℕ) :=
  coefficient v.1 v.2 * kernel v.1 v.2 F

public lemma slice_zero (p : ℕ) (h : ‖a‖ = 1) (l : a ≠ 1) :
    slice p a axis =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) 1)] (fun _ ↦ 0) := by
  have y (U : ↑components) (e : U ∈ Collar.block p) (V : ↑components) (t : V ∈ Collar.block p) :=
    distinct ((Collar.mem_block.mp e).trans (Collar.mem_block.mp t).symm) h
      (fun d ↦ l d.2)
  filter_upwards [(Finset.eventually_all _).mpr (fun U e ↦ (Finset.eventually_all _).mpr (y U e))]
    with w z
  exact Finset.sum_eq_zero fun U e ↦ Finset.sum_eq_zero fun V t ↦
    by simp [particle,axis,z U e V t]

public lemma slice_one (p : ℕ) :
    slice p 1 axis =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) 1)]
      (fun w ↦ ∑ U ∈ Collar.block p, flux (extended U) w) := by
  have y (U : ↑components) (e : U ∈ Collar.block p) :
      ∀ᶠ w in codiscreteWithin (Metric.sphere (0:ℂ) 1),
        (∑ V ∈ Collar.block p, particle axis w U (extended V (1*w))) =
          flux (extended U) w := by
    filter_upwards [select_one _ U e,(Finset.eventually_all (Collar.block p)).mpr
      (fun V _ ↦ static U (extended V 0))] with w t d
    rw [← t,one_mul]
    exact Finset.sum_congr rfl fun V b ↦ by simp [particle,axis,d V b]
  filter_upwards [(Finset.eventually_all _).mpr y] with w b
  exact Finset.sum_congr rfl b

public theorem mean_axis (p : ℕ) (h : ‖a‖ = 1) :
    mean p axis a = if a = 1 then (area p : ℂ) else 0 := by
  by_cases e : a = 1
  · subst a
    have c (U : ↑components) (_ : U ∈ Collar.block p) :=
      (Moving.flux_cont U).circleIntegrable zero_le_one
    have y : slice p 1 axis =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
        (fun w ↦ ∑ U ∈ Collar.block p, flux (extended U) w) := by
      rw [abs_one]
      exact slice_one p
    rw [mean,ite_eq_left rfl,Real.circleAverage_congr_codiscreteWithin y one_ne_zero,
      Real.circleAverage_fun_sum c,Collar.area_block,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun U _ ↦ Moving.flux_mean U
  have y : slice p a axis =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun _ ↦ 0) := by rw [abs_one]; exact slice_zero p h e
  rw [mean,ite_eq_right e,Real.circleAverage_congr_codiscreteWithin y one_ne_zero]
  rw [Real.circleAverage_const]

public theorem kernel_axis (p d : ℕ) : kernel p d axis = area p / (d:ℂ) := by
  rcases Nat.eq_zero_or_pos d with rfl|t
  · simp [kernel,RadialSum.average]
  rw [kernel,RadialSum.average,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr t),pow_zero,
    mean_axis p norm_one,ite_eq_left rfl]
  intro i e l
  rw [mean_axis _ (unit t i),ite_eq_right]
  exact (primitive t).pow_ne_one_of_pos_of_lt l (Finset.mem_range.mp e)

public lemma contribution_axis (p d : ℕ) :
    contribution axis (p,d) = coefficient p d / d * Moving.integral p := by
  rw [contribution,kernel_axis,Moving.integral_eq]
  ring

public theorem absolute : Summable (contribution axis) := by
  have v := Moving.attracting_integral.summable.norm.mul_of_nonneg hasSum_zeta_two.summable
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by dsimp; positivity)
  refine Summable.of_norm_bounded v fun ⟨p,d⟩ ↦ ?_
  rw [contribution_axis,norm_mul,norm_div,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (coefficient_bound p d)
    (Nat.cast_nonneg _)).trans_eq (by rw [div_div,← sq])) (norm_nonneg _)

public theorem by_period (p : ℕ) :
    HasSum (fun d ↦ contribution axis (p,d)) ((π:ℂ)^2/15 * Moving.integral p) := by
  rcases Nat.eq_zero_or_pos p with rfl|t
  · have z : Moving.integral 0 = 0 := by simp [Moving.integral]
    simp [contribution_axis,z]
  exact ((atom t).mul_right _).congr_fun (contribution_axis p)

public theorem attracting :
    HasSum (contribution axis) ((π:ℂ)^2/15 * (volume.real Periods.attracting:ℂ)) :=
  absolute.hasSum_iff.mpr ((absolute.hasSum.prod_fiberwise by_period).unique
    (Moving.attracting_integral.mul_left _))

public theorem unweighted :
    HasSum (fun v ↦ (-30/(π:ℂ)^2)*contribution axis v)
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  have t := (Moving.attracting_integral.mul_left (-2)).unique Moving.unweighted
  rw [← t]
  convert attracting.mul_left (-30/(π:ℂ)^2) using 1
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
