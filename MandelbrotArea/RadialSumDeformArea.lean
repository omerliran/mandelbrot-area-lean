module

public import MandelbrotArea.RadialSumDeformFilter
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
# Summing the entire area selector at every relative phase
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

open Product (axis)
variable {v : ℂ}

@[expose] public def amplitude (v s : ℂ) :=
  ∑' p : ℕ, multiplier p v * periodValue p s

public lemma amplified (v : ℂ) (p : ℕ) (h : ‖z‖ ≤ 1) :
    ‖multiplier p v * periodValue p z‖ ≤ area p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (selector_bound _ _)).trans (period_bound p h)

public theorem amplitude_sum (v : ℂ) (h : ‖z‖ ≤ 1) :
    HasSum (fun p ↦ multiplier p v * periodValue p z) (amplitude v z) :=
  (Summable.of_norm_bounded area_sum fun p ↦ amplified v p h).hasSum

public theorem amplitude_continuous (v : ℂ) : ContinuousOn (amplitude v) (closedBall 0 1) :=
  continuousOn_tsum (f:=fun p z ↦ multiplier p v * periodValue p z)
    (fun p ↦ continuousOn_const.mul (period_continuous p)) area_sum
    (fun p _ e ↦ amplified v p (mem_closedBall_zero_iff.mp e))

public theorem amplitude_analytic (v : ℂ) : AnalyticOnNhd ℂ (amplitude v) (ball 0 1) :=
  (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun p z ↦ multiplier p v * periodValue p z) area_sum
    (fun p ↦ (period_holomorphic p).const_mul _) isOpen_ball
    (fun p _ e ↦ amplified v p (mem_ball_zero_iff.mp e).le)).analyticOnNhd isOpen_ball

public theorem amplitude_one (z : ℂ) : amplitude 1 z = total z := by
  simp [amplitude,total,multiplier,select_one]

@[expose] public def channel (v s : ℂ) (x : ℕ × ℕ) :=
  (if v^(x.1*x.2) = 1 then Rotation.coefficient x.1 x.2 / x.2 else 0) * periodValue x.1 s

public theorem absolute (v : ℂ) (h : ‖z‖ ≤ 1) : Summable (channel v z) := by
  have y := (total_sum h).summable.norm.mul_of_nonneg hasSum_zeta_two.summable
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by dsimp; positivity)
  refine Summable.of_norm_bounded y fun ⟨p,d⟩ ↦ ?_
  rw [channel,norm_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split
  · rw [norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (coefficient_bound p d)
      (Nat.cast_nonneg _)).trans_eq (by rw [div_div,← sq])
  rw [norm_zero]
  positivity

public lemma period_zero (s : ℂ) : periodValue 0 s = 0 := by
  have h : Collar.block 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    exact fun U e ↦ (period_pos U).ne' (Collar.mem_block.mp e)
  simp [periodValue,entry,mass,h]

public theorem by_period (p : ℕ) (v s : ℂ) :
    HasSum (fun d ↦ channel v s (p,d)) ((π:ℂ)^2/15 * (multiplier p v * periodValue p s)) := by
  rcases Nat.eq_zero_or_pos p with rfl|t
  · simp [channel,period_zero]
  rw [← mul_assoc,mul_comm ((π:ℂ)^2/15)]
  exact (rotated_sum t v).mul_right _

public theorem channel_sum (v : ℂ) (h : ‖z‖ ≤ 1) :
    HasSum (channel v z) ((π:ℂ)^2/15 * amplitude v z) :=
  (absolute v h).hasSum_iff.mpr (((absolute v h).hasSum.prod_fiberwise
    (fun p ↦ by_period p _ _)).unique ((amplitude_sum v h).mul_left _))

public lemma axis_eq (n : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    moment n axis a v = ∑ p ∈ n.divisors, channel v (argument a 1) (p,n/p) := by
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
    (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  rw [axis_base _ (t.pow p),sub_zero,axis_kernel _ b (t.pow p) (by rw [norm_pow,h,one_pow]),
    ← pow_mul,part_eq _ t,channel]
  split <;> ring

public theorem axis_evaluation (t : Inside a) (h : ‖v‖ = 1) :
    HasSum (fun n ↦ moment n axis a v) ((π:ℂ)^2/15 * amplitude v (argument a 1)) := by
  let c := channel v (argument a 1)
  refine ((channel_sum v (argument_inside t norm_one).2).tsum_fiberwise
    (fun x : ℕ × ℕ ↦ x.1*x.2)).congr_fun fun n ↦ ?_
  let s := (fun y : ℕ × ℕ ↦ y.1*y.2) ⁻¹' {n}
  rw [tsum_subtype s c,axis_eq n t h]
  by_cases d : n = 0
  · have y : s.indicator c = fun _ ↦ 0 := by
      ext1 x
      by_cases l : x ∈ s
      · rw [Set.indicator_of_mem l]
        obtain ⟨p,m⟩ := x
        have b : p*m = n := l
        rcases Nat.mul_eq_zero.mp (b.trans d) with rfl|rfl
        · simp [c,channel,period_zero]
        simp [c,channel]
      exact Set.indicator_of_notMem l _
    rw [y,tsum_zero,d]
    simp
  rw [tsum_eq_sum (s:=n.divisorsAntidiagonal)]
  · rw [← Nat.sum_divisorsAntidiagonal (fun p d ↦ c (p,d))]
    refine Finset.sum_congr rfl fun i e ↦ ?_
    exact (Set.indicator_of_mem (s:=s) (Nat.mem_divisorsAntidiagonal.mp e).1 _).symm
  intro i e
  exact Set.indicator_of_notMem (s:=s) (fun y ↦ e (Nat.mem_divisorsAntidiagonal.mpr ⟨y,d⟩)) _

public theorem real_axis (t : Inside a) :
    HasSum (fun n ↦ moment n axis a 1) ((π:ℂ)^2/15 * total (argument a 1)) := by
  rw [← amplitude_one]
  exact axis_evaluation t norm_one

public theorem amplitudes (h : ‖v‖ = 1) :
    HasSum (fun n ↦ if v^n = 1 then centered axis n else 0)
      ((π:ℂ)^2/15 * ∑' p : ℕ, multiplier p v * (area p:ℂ)) := by
  have b := axis_evaluation one h
  simpa only [fun n ↦ axis_moment n one h,one_one,argument_one,norm_one,one_pow,
    Complex.ofReal_one,amplitude,period_one] using b

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
