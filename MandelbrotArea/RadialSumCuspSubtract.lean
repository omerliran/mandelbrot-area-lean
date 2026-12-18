module

public import MandelbrotArea.RadialSumCuspDrop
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
# Exact removal of the principal diagonal with a continuous remainder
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

@[expose] public def adjustment (q : ℕ) (x : ℝ) (n : ℕ) :=
  ticket q n / n * loss q x n

@[expose] public def adjustmentBound (q n : ℕ) :=
  (2*factorBound q) * (1 / (n:ℝ)^(3/2:ℝ))

public lemma adjustment_bound (t : q.Prime) (h : x ∈ Ioo 0 1) (n : ℕ) :
    ‖adjustment q x n‖ ≤ adjustmentBound q n := by
  have a : 0 ≤ loss q x n := tsum_nonneg (drop_nonneg t ⟨h.1,h.2.le⟩ n)
  rw [adjustment,norm_mul,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg a]
  refine (mul_le_mul (div_le_div_of_nonneg_right (ticket_bound _ _) (Nat.cast_nonneg _))
    (loss_bound t h n) a (by positivity)).trans_eq ?_
  rw [adjustmentBound,show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),Real.rpow_one,
    ←Real.sqrt_eq_rpow]
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp
  have b : 0 < Real.sqrt (n:ℝ) := by positivity
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]

public lemma adjustment_sum (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (adjustment q x) (π^2/(15*(q:ℝ)^2) * total q x - combined q x) := by
  refine (((ticket_moment t).mul_right (total q x)).sub (combined_sum t h)).congr_fun
    fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp [adjustment,ticket_zero]
  rw [adjustment,loss_eq t h e]
  field_simp

public lemma adjustment_limit (t : q.Prime) (n : ℕ) :
    Tendsto (fun x ↦ adjustment q x n) (𝓝[<] 1) (𝓝 (adjustment q 1 n)) := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp [adjustment,ticket_zero]
  exact (loss_limit t e).const_mul _

public lemma adjustment_majorant (q : ℕ) : Summable (adjustmentBound q) :=
  (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)).mul_left _

public theorem adjustment_endpoint (t : q.Prime) : Summable (adjustment q 1) :=
  Summable.of_norm_bounded (adjustment_majorant q) (fun n ↦
    le_of_tendsto (adjustment_limit t n).norm (left.mono fun _ h ↦ adjustment_bound t h n))

@[expose] public def regularTerm (q : ℕ) (x : ℝ) :=
  -(normal q * (π * (∑' n, adjustment q x n) + rest q x)) - 2*deficit q x

public theorem regular_limit (t : q.Prime) :
    Tendsto (regularTerm q) (𝓝[<] 1) (𝓝 (regularTerm q 1)) := by
  have a := tendsto_tsum_of_dominated_convergence (f:=adjustment q)
    (adjustment_majorant q) (adjustment_limit t)
    (left.mono fun _ h ↦ adjustment_bound t h)
  exact ((((a.const_mul π).add (rest_limit t)).const_mul (normal q)).neg).sub
    ((deficit_limit t).const_mul 2)

public theorem regular_eq (t : q.Prime) (h : x ∈ Ioo 0 1) :
    (Deform.transform q (↑(level q*x^2):ℂ)).re -
      2*(baseKernel q (Inner.cauchy (↑(level q*x^2):ℂ))).re = regularTerm q x := by
  rw [coefficient_eq t h,normalize t h,regularTerm,(adjustment_sum t h).tsum_eq,normal]
  have := t.pos
  field_simp
  ring

public lemma from_left (t : 0 < q) :
    ∀ᶠ b : ℝ in 𝓝[<] (level q), b ∈ Ioo 0 (level q) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (level_pos t))] with x u v
  exact ⟨v,u⟩

public theorem subtract (t : q.Prime) :
    Tendsto (fun b : ℝ ↦ (Deform.transform q b).re -
      2*(baseKernel q (Inner.cauchy b)).re)
      (𝓝[<] (level q)) (𝓝 (regularTerm q 1)) := by
  have a := level_pos t.pos
  have i (b : ℝ) (h : b ∈ Ioo 0 (level q)) :
      Real.sqrt (b / level q) ∈ Ioo 0 1 := by
    refine ⟨Real.sqrt_pos.mpr (div_pos h.1 a),?_⟩
    exact (Real.sqrt_lt_sqrt (div_nonneg h.1.le a.le)
      ((div_lt_one a).mpr h.2)).trans_eq Real.sqrt_one
  have e : Tendsto (fun b : ℝ ↦ Real.sqrt (b / level q)) (𝓝[<] (level q)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(from_left t.pos).mono fun _ h ↦ (i _ h).2⟩
    have d : ContinuousAt (fun b : ℝ ↦ Real.sqrt (b / level q)) (level q) := by fun_prop
    simpa [ContinuousWithinAt,div_self a.ne'] using d.continuousWithinAt (s:=Iio (level q))
  refine ((regular_limit t).comp e).congr' ?_
  filter_upwards [from_left t.pos] with b h
  rw [comp_apply,←regular_eq t (i b h),Real.sq_sqrt (div_nonneg h.1.le a.le),
    mul_div_cancel₀ _ a.ne']

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
