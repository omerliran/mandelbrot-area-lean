module

public import MandelbrotArea.RadialSumLogPotentialSeries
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Convergence and holomorphy of all exterior products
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

namespace Post.Potential

@[expose] public def logarithm (z w : ℂ) := ∑' U, move z U w

public theorem absolute (h : legal z) (l : 2 ≤ ‖z‖) (b : ‖w‖ < 1/64) :
    Summable (fun U ↦ move z U w) :=
  (double h l b).prod.congr fun U ↦ (single h l b U).tsum_eq

public theorem parallel (h : legal z) (l : 2 ≤ ‖z‖) (b : ‖w‖ < 1/64) :
    HasSum (fun n ↦ sumAt z n * w^n) (logarithm z w) := by
  have e := double h l b
  have d : logarithm z w = ∑' U, ∑' n, term z w U n :=
    tsum_congr fun U ↦ (single h l b U).tsum_eq.symm
  rw [d,← e.tsum_comm]
  exact e.prod_symm.prod.hasSum.congr_fun fun n ↦ (grid_sum h w n).tsum_eq.symm

public theorem product (h : legal z) (l : 2 ≤ ‖z‖) (b : ‖w‖ < 1/64) :
    HasProd (fun U ↦ relative z U w) (Complex.exp (logarithm z w)) := by
  refine (absolute h l b).hasSum.cexp.congr_fun fun U ↦ ?_
  rw [comp_apply,move]
  split_ifs with t
  · have e : w ∈ zone := mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 1/16)
    exact (Complex.exp_log (Complex.slitPlane_ne_zero (plane h l t e))).symm
  rw [relative,moved,missing t,add_zero,central_value,
    div_self (sub_ne_zero.mpr (h _)),Complex.exp_zero]

@[expose] public def window : Set ℂ := ball 0 (1/128)

public lemma within (b : w ∈ window) : ‖w‖ < 1/64 :=
  (mem_ball_zero_iff.mp b).trans (by norm_num)

public lemma subset : window ⊆ zone := ball_subset_ball (by norm_num)

public theorem analytic (h : legal z) (l : 2 ≤ ‖z‖) :
    AnalyticOnNhd ℂ (logarithm z) window := by
  let R : ℂ := 1/128
  have t : ‖R‖ = 1/128 := by norm_num [R,norm_div]
  have e := Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun n w ↦ sumAt z n * w^n)
    (parallel h l (show ‖R‖ < 1/64 by rw [t]; norm_num)).summable.norm
    (fun _ ↦ by fun_prop) (show IsOpen window from isOpen_ball) (by
      intro n w b
      rw [norm_mul,norm_mul,norm_pow,norm_pow,t]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp b).le _)
        (norm_nonneg _))
  exact (e.congr (fun _ b ↦ (parallel h l (within b)).tsum_eq.symm)).analyticOnNhd isOpen_ball

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
