module

public import MandelbrotArea.RadialSumCuspCoefficient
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
# The exact relative coefficient at the first singularity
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

public lemma ticket_moment (t : q.Prime) :
    HasSum (fun n : ℕ ↦ ticket q n / n) (π^2/(15*(q:ℝ)^2)) := by
  have a := (Complex.hasSum_re (multiple_sum one_pos q)).neg
  have e : Deform.selector 1 q * ((π:ℂ)^2/15) = -(↑(π^2/(15*(q:ℝ)^2):ℝ):ℂ) := by
    rw [Deform.selector,Rotation.unitary,ite_eq_left (Nat.coprime_one_right _),
      mu,ArithmeticFunction.moebius_apply_prime t]
    push_cast
    ring
  rw [e,Complex.neg_re,Complex.ofReal_re,neg_neg] at a
  refine a.congr_fun fun n ↦ ?_
  by_cases y : q ∣ n
  · rw [ticket,ite_eq_left y,ite_eq_left y,←Complex.ofReal_natCast,Complex.div_ofReal_re,neg_div]
  simp [ticket,y]

public theorem stride_limit (t : q.Prime) (n : ℕ) :
    Tendsto (fun x ↦ stride q x n/total q x) (𝓝[<] 1) (𝓝 (1/(n:ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp [stride_zero]
  have a := (total_limit t).const_div_atTop (mean q)
  have y := (tendsto_const_nhds (x:=1/(n:ℝ))).sub a
  rw [sub_zero] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y tendsto_const_nhds ?_ ?_
  · filter_upwards [left,(total_limit t).eventually_gt_atTop 0] with x h d
    have b := stride_lower t h e
    field_simp
    linarith only [b]
  filter_upwards [left,(total_limit t).eventually_gt_atTop 0] with x h d
  field_simp
  rw [mul_comm]
  exact stride_upper t h e

public theorem combined_limit (t : q.Prime) :
    Tendsto (fun x ↦ combined q x / total q x) (𝓝[<] 1)
      (𝓝 (π^2/(15*(q:ℝ)^2))) := by
  rw [←(ticket_moment t).tsum_eq]
  have a : Tendsto (fun x ↦ ∑' n, ticket q n * stride q x n / total q x) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, ticket q n / n)) := by
    refine tendsto_tsum_of_dominated_convergence squares (fun n ↦ ?_) ?_
    · simpa only [← mul_div_assoc,mul_one] using (stride_limit t n).const_mul (ticket q n)
    filter_upwards [left,(total_limit t).eventually_gt_atTop 0] with x h d n
    rw [norm_div,norm_mul,Real.norm_of_nonneg d.le,Real.norm_of_nonneg (stride_nonneg _ _ _),
      div_le_iff₀ d]
    exact weight_upper t h n
  refine a.congr' ?_
  filter_upwards [left] with x h
  exact ((combined_sum t h).div_const _).tsum_eq

public theorem relative (t : q.Prime) :
    Tendsto (fun x : ℝ ↦ (Deform.transform q (↑(level q*x^2):ℂ)).re / total q x)
      (𝓝[<] 1) (𝓝 (2*π)) := by
  have a := (((combined_limit t).const_mul π).sub
    ((rest_limit t).div_atTop (total_limit t))).const_mul (normal q)
  have b := t.pos
  rw [show normal q * (π * (π^2/(15*(q:ℝ)^2))-0) = 2*π by
    rw [normal];field_simp;ring] at a
  refine a.congr' ?_
  filter_upwards [left] with x h
  rw [coefficient_eq t h]
  ring

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
