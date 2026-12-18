module

public import MandelbrotArea.RadialSumLogCommonLambert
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
# A finite Lambert limit for the unweighted incoming derivatives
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

namespace Common

open Gap

@[expose] public def angleWeight (z : ℂ) (q : ℕ) :=
  (q:ℂ) * (1-z) * z^q / (1-z^q)

@[expose] public def damped (j : ℕ) (z : ℂ) (q : ℕ) :=
  if 1 < q then angleWeight z q * incomingValue j q else 0

public lemma not_one (l : ‖z‖ < 1) : z ≠ 1 := fun e ↦ l.ne (by rw [e,norm_one])

public lemma not_one_pow (l : ‖z‖ < 1) (h : 0 < q) :
    1-z^q ≠ 0 := sub_ne_zero.mpr (not_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) l h.ne')).symm

public lemma weight_limit (h : 0 < q) :
    Tendsto (fun z ↦ angleWeight z q) (𝓝[ball (0:ℂ) 1] 1) (𝓝 1) := by
  have b : (∑ i ∈ Finset.range q, (1:ℂ)^i) = q := by simp
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have d : ContinuousAt (fun z : ℂ ↦ (q:ℂ) * z^q / ∑ i ∈ Finset.range q, z^i) 1 :=
    (continuousAt_const.mul (continuousAt_id.pow q)).div (by fun_prop) (b ▸ a)
  have e := d.tendsto.mono_left (nhdsWithin_le_nhds (s:=ball (0:ℂ) 1))
  rw [b,one_pow,mul_one,div_self a] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with z u
  have l := mem_ball_zero_iff.mp u
  rw [angleWeight,geom_sum_eq (not_one l),div_div_eq_mul_div,
    ← neg_sub z 1,← neg_sub (z^q) 1,div_neg]
  ring

public lemma damped_sum (j : ℕ) (l : ‖z‖ < 1) :
    HasSum (damped j z) (((1-z)*transfer j z - z*speed j 1)/(j+1:ℂ)) := by
  refine ((((lambert j l).mul_left (1-z)).sub (hasSum_ite_eq (1:ℕ)
    (z*speed j 1))).div_const _).congr_fun fun q ↦ ?_
  rcases lt_trichotomy q 1 with a|rfl|a
  · have y : q = 0 := by omega
    simp [damped,y]
  · have d : 1-z ≠ 0 := sub_ne_zero.mpr (not_one l).symm
    have b : signed j 1 = speed j 1 := by simpa using balance j 1
    rw [damped,ite_eq_right (lt_irrefl 1),ite_eq_left rfl,pow_one,b,mul_div_cancel₀ _ d,
      mul_comm (speed j 1),sub_self,zero_div]
  rw [damped,ite_eq_left a,ite_eq_right a.ne',sub_zero,regroup,angleWeight]
  have t := Post.Inverted.number j
  field_simp

public lemma transfer_bound (j : ℕ) (l : ‖z‖ < 1) : ‖transfer j z‖ ≤ budget j := by
  have a (n : ℕ) : ‖(n:ℂ) * speed j n * z^n‖ ≤ ‖(n:ℂ) * speed j n‖ := by
    rw [norm_mul _ (z^n),norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l.le)
  have e := (summable_speed j).norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) a
  exact (norm_tsum_le_tsum_norm e).trans (e.tsum_le_tsum a (summable_speed j).norm)

public theorem transfer_zero (j : ℕ) :
    Tendsto (fun z ↦ (1-z)*transfer j z) (𝓝[ball (0:ℂ) 1] 1) (𝓝 0) := by
  have e : ContinuousAt (fun z : ℂ ↦ ‖1-z‖ * budget j) 1 := by fun_prop
  have d := e.tendsto.mono_left (nhdsWithin_le_nhds (s:=ball (0:ℂ) 1))
  rw [sub_self,norm_zero,zero_mul] at d
  refine squeeze_zero_norm' ?_ d
  filter_upwards [self_mem_nhdsWithin] with z y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (transfer_bound j (mem_ball_zero_iff.mp y)) (norm_nonneg _)

public theorem damped_limit (j : ℕ) :
    Tendsto (fun z ↦ ∑' q, damped j z q) (𝓝[ball (0:ℂ) 1] 1)
      (𝓝 (-speed j 1 / (j+1:ℂ))) := by
  have a := ((transfer_zero j).sub
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (speed j 1))).div_const (j+1:ℂ)
  rw [one_mul,zero_sub] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with z t
  exact (damped_sum j (mem_ball_zero_iff.mp t)).tsum_eq.symm

public theorem reciprocal_limit :
    Tendsto (fun z ↦ ∑' q, damped 0 z q) (𝓝[ball (0:ℂ) 1] 1) (𝓝 (3/2:ℂ)) := by
  have h := damped_limit 0
  norm_num [reciprocal_speed one_pos] at h
  exact h

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
