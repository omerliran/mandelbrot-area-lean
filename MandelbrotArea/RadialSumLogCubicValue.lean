module

public import MandelbrotArea.RadialSumLogCubicTrilog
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
# The unweighted identity after removing the cubic contribution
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

namespace Cubic

public lemma even_second :
    HasSum (fun n ↦ if 2 ∣ n then term (1/8) n else 0) (dilog (1/64)/4) := by
  apply (twice_injective.hasSum_iff ?_).mp
  · refine ((dilog_sum (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num)).div_const 4).congr_fun
      fun i ↦ ?_
    rw [comp_apply,ite_eq_left (dvd_mul_right _ _),term,term,pow_mul,
      show (1/8:ℝ)^2 = 1/64 by norm_num]
    push_cast
    ring
  intro n h
  exact ite_eq_right (fun d ↦ h (by obtain ⟨i,e⟩ := d; exact ⟨i,e.symm⟩))

@[expose] public def extra := 3*(27/22:ℝ)^2*(9/88) * (dilog (1/8) - dilog (1/64)/4 - 1/8)

public theorem odd_sum : HasSum odd extra := by
  have x := dilog_sum (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)
  have b := (x.sub even_second).sub (hasSum_ite_eq (1:ℕ) (1/8:ℝ))
  refine (b.mul_left (3*(27/22)^2*(9/88))).congr_fun fun n ↦ ?_
  by_cases h : n = 1
  · norm_num [h,odd,delta,term]
  rw [odd,main,mean,delta,term]
  by_cases k : 2 ∣ n
  · simp [k,h]
  rw [ite_eq_right k,ite_eq_left (show 2 < n ∧ ¬ 2 ∣ n by omega),← cube_scale]
  simp only [h,ite_false,sub_zero]
  ring

@[expose] public def value := (base + extra)/3

public theorem value_sum : HasSum mass (base + extra) := principal_sum.add odd_sum

public theorem value_pos : 0 < value := by
  rw [value,← value_sum.tsum_eq]
  exact div_pos (value_sum.summable.tsum_pos mass_nonneg 3 mass_three) (by norm_num)

@[expose] public def residual (n : ℕ) := π/3 * (cube n - mass n)

public theorem residual_nonneg (n : ℕ) : 0 ≤ residual n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (mass_le n))

public theorem residual_sum : HasSum residual
    ((∑' x, uncurry chargeAt x) - (∑' x, uncurry (Test.energy lens) x) - π * value) := by
  rw [show π*value = π/3*(base+extra) by unfold value; ring]
  exact (cube_sum.sub (value_sum.mul_left (π/3))).congr_fun fun _ ↦ mul_sub _ _ _

public theorem chart_losses : (∑' U, Test.leftover lens U) =
    π * value + (∑' n, residual n) + ∑' U, excess U := by
  rw [losses,cube_sum.tsum_eq,residual_sum.tsum_eq]
  ring

public theorem area : volume.real attracting =
    7*π/16 + π*(lensValue + Variance.reward + value) + (∑' n, Variance.remaining n) +
      (∑' n, residual n) + ∑' U, excess U := by
  rw [Variance.area,chart_losses]
  ring

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((7*π/16 + π*(lensValue + Variance.reward + value) + (∑' n, Variance.remaining n) +
        (∑' n, residual n) + ∑' U, excess U : ℝ) : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,area]

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
