module

public import MandelbrotArea.RadialSumLogPostOrigin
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
# Analytic control at the center of the cardioid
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

public lemma small (a : ‖c‖ < 1/4) (n : ℕ) : ‖critical n c‖ ≤ 2*‖c‖ := by
  induction n with
  | zero => change ‖c‖ ≤ _; linarith [norm_nonneg c]
  | succ n ih =>
    rw [critical]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    nlinarith [norm_nonneg c,norm_nonneg (critical n c)]

public lemma no_zero (a : ‖c‖ < 1/4) (b : c ≠ 0) (n : ℕ) : critical n c ≠ 0 := by
  cases n with
  | zero => exact b
  | succ n =>
    intro h
    have e : critical n c ^ 2 = -c := eq_neg_of_add_eq_zero_left h
    have q := congrArg norm e
    rw [norm_pow,norm_neg] at q
    have v := small a n
    nlinarith [norm_nonneg (critical n c),mul_pos (norm_pos_iff.mpr b) (show 0 < 1/4-‖c‖ by linarith)]

public lemma near_zero : ∀ᶠ c in 𝓝[≠] (0:ℂ), ∀ n, critical n c ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/4))] with c b a
  exact no_zero (mem_ball_zero_iff.mp a) b

public lemma pos_analytic (n : ℕ) : AnalyticAt ℂ (fun c ↦ pos c n) 0 := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [pos]
    exact analyticAt_const.fun_add (analyticAt_id.fun_mul (ih.fun_pow _))

public lemma jet_analytic (a : AnalyticAt ℂ f 0) (n : ℕ) :
    AnalyticAt ℂ (fun c ↦ jet c (f c) n) 0 := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [jet,factor]
    exact ih.fun_mul (((a.fun_add (pos_analytic n)).fun_pow _).fun_div
      (analyticAt_const.fun_mul (pos_analytic (n+1))) (by rw [origin_pos]; norm_num))

public theorem amplitude_analytic (a : AnalyticAt ℂ f 0) (n : ℕ) :
    AnalyticAt ℂ (fun c ↦ amplitude n c (f c)) 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    conv => arg 2; ext c; rw [amplitude_rec]
    refine (analyticAt_const.fun_mul (jet_analytic a n)).fun_sub
      (Finset.analyticAt_fun_sum _ (fun i h ↦ ?_))
    exact (ih i (Finset.mem_range.mp h)).fun_mul (jet_analytic a _)

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
