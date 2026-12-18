module

public import MandelbrotArea.RadialSumChebyshevOrbit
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
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The chart resolvent formula on the entire repelling locus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

open Exterior (entry resolvent)

public theorem separate (h : Repelling c) (U : ↑components) (l : ‖w‖ ≤ 1) :
    c ≠ extended U w := by
  rintro rfl
  have e : w ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr l
  have t : extended U w ∈ closure (layer (period U)) := by
    exact mem_closure_iff_frequently.mpr ((at_circle U l).continuousAt.tendsto.frequently
      ((mem_closure_iff_frequently.mp e).mono fun _ r ↦
        period_spec U (Spectrum.inside U (mem_ball_zero_iff.mp r))))
  obtain ⟨z,_,d,k⟩ := near_layer (period_pos U) t
  exact k.not_gt (h _ (period_pos U) _ d)

public theorem series (h : Repelling c) (U : ↑components) (l : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ coeff (entry c U) k * w^k) (entry c U w) := by
  have y : AnalyticOnNhd ℂ (entry c U) (closedBall 0 1) := by
    intro z i
    have a := mem_closedBall_zero_iff.mp i
    have v := at_circle U a
    exact ((analyticAt_const.fun_sub v).fun_inv
      (sub_ne_zero.mpr (separate h U a))).fun_mul v.deriv
  obtain ⟨δ,t,b⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ (entry c U)) (fun z e ↦ y z e)
  rw [thickening_closedBall t zero_le_one] at b
  have g : AnalyticOnNhd ℂ (entry c U) (ball 0 (δ+1)) := fun _ e ↦ b e
  refine (Complex.hasSum_taylorSeries_on_ball g.differentiableOn
    (mem_ball_zero_iff.mpr (l.trans_lt (lt_add_of_pos_left _ t)))).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

public theorem formula (h : Repelling c) (t : 0 < p) (l : ‖w‖ ≤ 1) :
    (p:ℂ)*Exterior.block p c w = resolvent p c w := by
  have y := (hasSum_sum (s:=Collar.block p) (fun U _ ↦ series h U l)).mul_left (p:ℂ)
  refine y.unique ((Exterior.resolvent_series h t l).congr_fun fun k ↦ ?_)
  rw [Exterior.exact_entry h t,mul_assoc,Finset.sum_mul]

@[expose] public def Fast (c : ℂ) := ∀ n, 0 < n → ∀ z ∈ fixed c n, (2:ℝ)^n ≤ ‖mulAt c z n‖

public lemma Fast.repelling (l : Fast c) : Repelling c := by
  intro n t z e
  have h : z ∈ fixed c n := (fixed_iff t).mpr ((state _ _ _).1.symm.trans e)
  exact (one_lt_pow₀ (by norm_num : (1:ℝ)<2) t.ne').trans_le (l n t z h)

public theorem fast_tip : Fast (-2) := fun _ t _ h ↦ lower t h

public lemma boundary_metric (h : ‖c‖ = 2) (z : ℂ) (n : ℕ) :
    ((2:ℝ)^n)^2 * (4-‖Periods.point c z n‖^2) ≤ ‖mulAt c z n‖^2 * (4-‖z‖^2) := by
  induction n with
  | zero => simp [mulAt,Periods.point,orbit]
  | succ n ih =>
    let w := Periods.point c z n
    have a : 4-‖quad c w‖^2 ≤ ‖w‖^2 * (4-‖w‖^2) := by
      have d := abs_norm_sub_norm_le (w^2) (-c)
      rw [norm_pow,norm_neg,sub_neg_eq_add,h] at d
      have e : (‖w‖^2-2)^2 ≤ ‖quad c w‖^2 := sq_le_sq.mpr (d.trans (le_abs_self _))
      nlinarith
    rw [pow_succ (2:ℝ),point_step,mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    change (2^n * 2)^2 * (4-‖quad c w‖^2) ≤ (2*‖w‖*‖mulAt c z n‖)^2 * (4-‖z‖^2)
    change (2^n)^2 * (4-‖w‖^2) ≤ _ at ih
    linear_combination 4*((2:ℝ)^n)^2*a + 4*‖w‖^2*ih

public theorem fast_boundary (h : ‖c‖ = 2) : Fast c := by
  intro n t z y
  by_cases b : ‖z‖ < 2
  · have a : 0 < 4-‖z‖^2 := by nlinarith [norm_nonneg z]
    have d := boundary_metric h z n
    rw [show Periods.point c z n = z from (fixed_iff t).mp y] at d
    exact le_of_sq_le_sq (le_of_mul_le_mul_right d a) (norm_nonneg _)
  suffices ∀ m, 2 ≤ ‖Periods.point c z m‖ ∧ (2:ℝ)^m ≤ ‖mulAt c z m‖ from (this n).2
  intro m
  induction m with
  | zero => exact ⟨le_of_not_gt b,by simp [mulAt,orbit]⟩
  | succ m ih =>
    rw [point_step,mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,pow_succ']
    constructor
    · have v := norm_sub_norm_le (Periods.point c z m ^ 2) (-c)
      rw [norm_pow,norm_neg,h,sub_neg_eq_add] at v
      exact le_trans (by nlinarith [ih.1]) v
    exact mul_le_mul (by linarith [ih.1]) ih.2 (by positivity) (by positivity)

public theorem fast (h : 2 ≤ ‖c‖) : Fast c := by
  rcases h.eq_or_lt with e|e
  · exact fast_boundary e.symm
  obtain ⟨B,b,d⟩ := Exterior.radius e
  exact fun n t _ l ↦ (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ 2*B) n).trans
    (Exterior.multiplier b d t ((fixed_iff t).mp l))

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
