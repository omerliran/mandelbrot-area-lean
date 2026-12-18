module

public import MandelbrotArea.RadialSumOffsetInfinity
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
# The bivariate series of rational row functions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

@[expose] public def grid (a w : ℂ) (n m : ℕ) :=
  allPairs n (2*n+m) * a^n * w⁻¹^(m+1)

@[expose] public def profile (m : ℕ) (a : ℂ) :=
  ∑' n, allPairs n (2*n+m) * a^n

public theorem absolute (h : 128*‖a‖ < 1) (t : radius < ‖w‖) :
    Summable (uncurry (grid a w)) := by
  have v : radius*‖w⁻¹‖ < 1 := by
    rw [norm_inv,← div_eq_mul_inv]
    exact (div_lt_one (positive.trans t)).mpr t
  have i := summable_geometric_of_lt_one (by positivity) h
  have j := summable_geometric_of_lt_one (mul_nonneg positive.le (norm_nonneg _)) v
  have d := i.mul_of_nonneg j (fun _ ↦ by positivity)
    (fun _ ↦ pow_nonneg (mul_nonneg positive.le (norm_nonneg _)) _)
  refine (d.mul_left (4*‖w⁻¹‖)).of_norm_bounded ?_
  rintro ⟨n,m⟩
  rw [uncurry,grid,norm_mul,norm_mul,norm_pow,norm_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (tail_bound n m) (by positivity)) (by positivity)).trans_eq ?_
  dsimp
  rw [mul_pow,mul_pow,pow_succ ‖w⁻¹‖]
  ring

public theorem across (a : ℂ) (t : radius < ‖w‖) (n : ℕ) :
    HasSum (grid a w n) ((a*w^2)^n * Project.fraction n w) := by
  have e := (hasSum_nat_add_iff' (2*n)).mpr (expansion n t)
  rw [Finset.sum_eq_zero,sub_zero] at e
  · have h := norm_pos_iff.mp (positive.trans t)
    refine (e.mul_left ((a*w^2)^n)).congr_fun fun m ↦ ?_
    rw [grid,add_comm m (2*n),mul_pow,← pow_mul,
      show 2*n+m+1=2*n+(m+1) by omega,pow_add w⁻¹ (2*n),inv_pow w (2*n)]
    field_simp
  intro i h
  rw [Project.early (Finset.mem_range.mp h),zero_mul]

public theorem joint (h : 128*‖a‖ < 1) (t : radius < ‖w‖) :
    HasSum (fun n ↦ (a*w^2)^n * Project.fraction n w)
      (∑' m, profile m a * w⁻¹^(m+1)) := by
  have d := absolute h t
  have e := d.hasSum.prod_fiberwise (across a t)
  rw [d.tsum_prod] at e
  simp only [uncurry] at e
  rw [← d.tsum_comm] at e
  simpa only [grid,profile,tsum_mul_right] using e

public theorem down (h : 128*‖a‖ < 1) (t : radius < ‖w‖) :
    HasSum (fun m ↦ profile m a * w⁻¹^(m+1))
      (∑' n, (a*w^2)^n * Project.fraction n w) := by
  rw [(joint h t).tsum_eq]
  apply Summable.hasSum
  have e := (absolute h t).prod_symm.prod
  simpa only [uncurry,Prod.swap_prod_mk,grid,profile,tsum_mul_right] using e

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
