module

public import MandelbrotArea.RadialSumDiskEnergy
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
# The moving inverse radius controls the negative Fourier part
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def rate (q : ℕ) : ℝ := ‖scaleAt q‖⁻¹ * 16

public lemma rate_lower (t : 0 < q) : 16 ≤ rate q := by
  have a := norm_pos_iff.mpr (scale_inside t).1
  have l := (scale_inside t).2
  exact le_mul_of_one_le_left (by norm_num) ((one_le_inv₀ a).mpr l)

public lemma rate_pos (t : 0 < q) : 0 < rate q := (by norm_num : (0:ℝ)<16).trans_le (rate_lower t)

public theorem rate_limit : Tendsto rate atTop (𝓝 16) := by
  unfold rate
  simpa only [norm_one,inv_one,one_mul] using
    (scale_tendsto.norm.inv₀ (by rw [norm_one];norm_num)).mul_const (16:ℝ)

public lemma negative_bound (j n : ℕ) (t : 0 < q) (e : k ∈ Finset.range (j+1+1)) :
    ‖scaleAt q^k / scaleAt q^(j+1) * selected n (j+1) (Rotation.regular j 1) k‖ ≤
      (↑(j+1):ℝ) * rate q^(j+1) := by
  have l := Nat.le_of_lt_succ (Finset.mem_range.mp e)
  have a : ‖(k:ℂ)-↑(j+1)‖ ≤ (↑(j+1):ℝ) := by
    rw [norm_sub_rev,←Nat.cast_sub l,Complex.norm_natCast]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have y : ‖scaleAt q^k / scaleAt q^(j+1)‖ ≤ ‖scaleAt q‖⁻¹^(j+1) := by
    rw [norm_div,norm_pow,norm_pow,div_eq_mul_inv,←inv_pow]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (scale_inside t).2)
  unfold selected
  split
  · rw [norm_mul,Rotation.energy,norm_mul,norm_mul,Complex.norm_conj]
    have u := Inner.regular_bound j k
    refine (mul_le_mul y (mul_le_mul (mul_le_mul a u (norm_nonneg _) (by positivity))
      u (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [rate,show (16:ℝ)=4*4 by norm_num,mul_pow,mul_pow]
    ring
  rw [mul_zero,norm_zero]
  have := rate_pos t
  positivity

public lemma polar_bound (j n : ℕ) (t : 0 < q) :
    ‖Deform.polar j 1 n (scaleAt q)‖ ≤ 2*(↑(j+1):ℝ)^2 * rate q^(j+1) := by
  have := rate_pos t
  rw [Deform.polar,Rotation.shift,ite_eq_left rfl,Deform.principal]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ h ↦ negative_bound j n t h)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]) (by positivity)

public lemma boundary_bound (j : ℕ) (t : 0 < q) (e : 0 < n) :
    ‖Deform.boundary j n (scaleAt q)‖ ≤ π * (2*(↑(j+1):ℝ)^2 * rate q^(j+1)) := by
  rw [Deform.boundary,Finset.sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,e.ne'⟩),Nat.div_one,pow_one,norm_mul]
  · have b := (Rotation.coefficient_bound 1 n).trans (div_le_self zero_le_one (by exact_mod_cast e))
    refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
    rw [norm_mul]
    exact mul_le_mul (Inner.scale_bound _) (polar_bound j n t) (norm_nonneg _) Real.pi_pos.le
  intro p _ h
  rw [off_main_polar h,mul_zero,mul_zero]

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
