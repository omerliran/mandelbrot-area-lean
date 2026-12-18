module

public import MandelbrotArea.RadialSumCutSupport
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Positive error and uniform convergence along the entire cut
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

public lemma clipped_mono (p : ℕ) (t : Inside a) (h : r ≤ s) :
    clipped p a r ≤ clipped p a s := by
  exact Finset.sum_le_sum fun U _ ↦
    measureReal_mono (inter_subset_inter_left _ (ball_subset_ball h))
      (measure_ne_top_of_subset (inter_subset_right.trans (domain_sub U t)) (finite U))

public lemma loss_mono (p : ℕ) (t : Inside a) (h : r ≤ s) :
    clipped p 1 r - clipped p a r ≤ clipped p 1 s - clipped p a s := by
  rw [clipped_loss p t r,clipped_loss p t s]
  exact Finset.sum_le_sum fun U _ ↦
    measureReal_mono (inter_subset_inter_left _ (ball_subset_ball h))
      (measure_ne_top_of_subset (inter_subset_right.trans sdiff_subset) (finite U))

@[expose] public def error (q : ℕ) (r : ℝ) :=
  Jump.signal q (kernelLog r) + 2 * profile r

public theorem error_mono (t : q.Prime) (d : 0 ≤ r) (h : r ≤ s) :
    error q r ≤ error q s := by
  refine hasSum_le (fun p ↦ ?_)
    ((branch_sum t d).add ((profile_sum r).mul_left 2))
    ((branch_sum t (d.trans h)).add ((profile_sum s).mul_left 2))
  have u := (radius_inside t.pos).pow p
  dsimp only [weight]
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left (clipped_mono p u h) (by positivity))
      (mul_le_mul_of_nonneg_left (clipped_mono p Deform.one h) (by norm_num))
  linarith [loss_mono p u h]

public lemma error_zero (t : q.Prime) : error q 0 = 0 := by
  simp [error,signal_start t le_rfl (Disk.floor_pos t.pos).le,profile]

public theorem error_bounds (t : q.Prime) (d : 0 ≤ r) :
    error q r ∈ Icc 0 (Jump.signal q Jump.logarithm + 2 * volume.real attracting) := by
  refine ⟨(error_zero t).symm.le.trans (error_mono t le_rfl d),?_⟩
  refine (error_mono t d (le_max_left r 2)).trans_eq ?_
  rw [error,signal_end t (le_max_right _ _),profile_end (le_max_right _ _)]

public theorem error_tendsto :
    Tendsto (fun n ↦ Jump.signal (Deform.prime n) Jump.logarithm +
      2 * volume.real attracting) atTop (𝓝 0) := by
  have t := Complex.continuous_re.continuousAt.tendsto.comp Jump.ordinary_limit
  rw [unweighted_total,total_one] at t
  have l : Tendsto (fun n ↦ Jump.signal (Deform.prime n) Jump.logarithm)
      atTop (𝓝 (-2 * volume.real attracting)) := by
    simpa [Function.comp_def] using t
  simpa using l.add_const (2 * volume.real attracting)

public theorem uniform :
    TendstoUniformlyOn (fun n r ↦ Jump.signal (Deform.prime n) (kernelLog r))
      (fun r ↦ -2 * profile r) atTop (Ici 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε b ↦ ?_
  filter_upwards [error_tendsto.eventually (gt_mem_nhds b)] with n e
  intro r d
  have l := error_bounds (is_prime n) d
  rw [dist_comm,Real.dist_eq,neg_mul,sub_neg_eq_add]
  change |error (Deform.prime n) r| < ε
  rw [abs_of_nonneg l.1]
  exact l.2.trans_lt e

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
