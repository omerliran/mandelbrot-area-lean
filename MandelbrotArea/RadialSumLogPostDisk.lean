module

public import MandelbrotArea.RadialSumLogPostAggregate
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Simultaneous convergence on one common disk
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

@[expose] public def zone : Set ℂ := ball 0 (1/16)
@[expose] public def boundary : ℂ := 1/16

public lemma inside_zero : (0:ℂ) ∈ zone := mem_ball_self (by norm_num)
public lemma zone_open : IsOpen zone := isOpen_ball
public lemma connected : IsPreconnected zone := (convex_ball _ _).isPreconnected

public lemma small_norm (b : z ∈ zone) : ‖z‖ < 1/16 := mem_ball_zero_iff.mp b
public lemma convergence (b : z ∈ zone) : ‖z‖ < 1/8 := by linarith [small_norm b]

public lemma boundary_norm : ‖boundary‖ = 1/16 := by norm_num [boundary,norm_div]
public lemma radius : ‖boundary‖ < 1/8 := by rw [boundary_norm]; norm_num

public lemma sample_dom (b : z ∈ zone) (m : ℕ) (U : ↑components) (n : ℕ) :
    ‖sample m z U n‖ ≤ ‖sample m boundary U n‖ := by
  unfold sample
  split_ifs
  · rw [norm_mul,norm_mul,norm_pow,norm_pow,boundary_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (small_norm b).le _)
      (norm_nonneg _)
  exact le_rfl

public lemma sample_diff (m : ℕ) (U : ↑components) (n : ℕ) :
    DifferentiableOn ℂ (fun z ↦ sample m z U n) zone := by
  unfold sample
  split_ifs <;> fun_prop

public theorem change_analytic (b : m ≤ 1) (U : ↑components) : AnalyticOnNhd ℂ (change m U) zone :=
  (Complex.differentiableOn_tsum_of_summable_norm (F:=fun n z ↦ sample m z U n)
    (change_sum b radius U).summable.norm (sample_diff m U) zone_open
      (fun n _ a ↦ sample_dom a m U n)).analyticOnNhd zone_open

public lemma double_sum (b : m ≤ 1) (a : z ∈ zone) :
    aggregate m z = ∑' x, uncurry (sample m z) x := by
  rw [(summable b (convergence a)).tsum_prod]
  rfl

public theorem aggregate_analytic (b : m ≤ 1) : AnalyticOnNhd ℂ (aggregate m) zone := by
  have g := Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun x : ↑components × ℕ ↦ fun z ↦ sample m z x.1 x.2)
    (summable b radius).norm (fun x ↦ sample_diff m x.1 x.2) zone_open
      (fun x _ a ↦ sample_dom a m x.1 x.2)
  exact (g.congr (fun _ a ↦ double_sum b a)).analyticOnNhd zone_open

public theorem displacement_bound (a : z ∈ zone) (U : ↑components) :
    ‖change 1 U z‖ ≤ 1/12 := by
  have t := (hasSum_nat_add_iff' 2).mpr (change_sum (le_refl 1) (convergence a) U)
  have u : sample 1 z U 0 = 0 := ite_eq_right (fun h ↦ (lt_irrefl _) (grid_iff.mp h).2.2)
  have v : sample 1 z U 1 = 0 := by
    apply ite_eq_right
    intro h
    obtain ⟨d,s,_⟩ := grid_iff.mp h
    exact d.ne' (Nat.eq_one_of_dvd_one s)
  rw [Finset.sum_range_succ,Finset.sum_range_one,u,v,zero_add,sub_zero] at t
  have e := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
    (by norm_num)).mul_right ((1/4)^2)
  rw [show (1-1/4:ℝ)⁻¹ * (1/4)^2 = 1/12 by norm_num] at e
  refine t.norm_le_of_bounded e fun n ↦ ?_
  apply (sample_dom a 1 U _).trans
  apply (sample_bound (le_refl 1) boundary U _).trans
  rw [boundary_norm,Nat.add_sub_cancel,← mul_pow,
    show (4:ℝ)*(1/16) = 1/4 by norm_num,pow_add]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
