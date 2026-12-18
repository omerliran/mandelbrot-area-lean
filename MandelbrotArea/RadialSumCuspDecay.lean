module

public import MandelbrotArea.RadialSumCuspBound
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
# Summable bounds for oppositely signed divisor blocks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public theorem point_bound (t : q.Prime) (h : x ∈ Ioo 0 1) (e : ‖z‖=1) (u : 0 < j) :
    (integrand q x j z).re ≤ span q * smooth (j*floorRadius q) z := by
  rw [integrand_re t h e u]
  have i := mul_nonneg (floor_pos t.pos).le (angle e)
  refine mul_le_mul (slope_bound t h e) ?_ (by positivity) (span_pos t).le
  rw [smooth,mul_assoc,←one_div,le_div_iff₀ (by positivity)]
  have b := one_add_mul_le_pow (by linarith : -2 ≤ floorRadius q*(1-z.re)) j
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [←mul_pow]
  exact pow_le_one₀ (by positivity) (contraction t h e)

public theorem envelope (t : q.Prime) (h : x ∈ Ioo 0 1) (u : 0 < j) :
    mode q x j ≤ span q / Real.sqrt (1+2*(j*floorRadius q)) := by
  have b : 0 ≤ (j:ℝ)*floorRadius q := mul_nonneg (Nat.cast_nonneg _) (floor_pos t.pos).le
  have c := int_cont t h j
  have w : mode q x j = circleAverage (Complex.reCLM ∘ integrand q x j) 0 1 := by
    rw [Complex.reCLM.circleAverage_comp_comm
      (ContinuousOn.circleIntegrable zero_le_one c)]
    unfold integrand
    rw [←parseval t h u]
    rfl
  rw [w,div_eq_mul_inv,←smooth_average b,←smul_eq_mul,←Real.circleAverage_fun_smul]
  exact Real.circleAverage_mono (ContinuousOn.circleIntegrable zero_le_one
    (Complex.reCLM.continuous.comp_continuousOn c))
    (ContinuousOn.circleIntegrable zero_le_one
      ((show ContinuousOn (fun _ : ℂ ↦ span q) (Metric.sphere 0 1)
        from continuousOn_const).smul (smooth_cont b)))
    fun z e ↦ point_bound t h (by simpa using e) u

@[expose] public def factorBound (q : ℕ) := span q / Real.sqrt (2*floorRadius q)

public lemma factor_pos (t : q.Prime) : 0 < factorBound q :=
  div_pos (span_pos t) (Real.sqrt_pos.mpr (mul_pos two_pos (floor_pos t.pos)))

public theorem decay (t : q.Prime) (h : x ∈ Ioo 0 1) (u : 0 < j) :
    mode q x j ≤ factorBound q / Real.sqrt j := by
  have i := floor_pos t.pos
  refine (envelope t h u).trans ?_
  rw [factorBound,div_div,←Real.sqrt_mul (by positivity)]
  exact div_le_div_of_nonneg_left (span_pos t).le (by positivity)
    (Real.sqrt_le_sqrt (by linarith))

public lemma energy_first (t : q.Prime) (u : 0 < j) (m : ℕ) :
    energy q j m ≤ (m:ℝ)*prob q j m := by
  rcases Nat.eq_zero_or_pos m with rfl|v
  · simp [energy]
  have a := (prob_sum t u).summable.le_tsum m (fun i _ ↦ prob_nonneg t.pos j i)
  rw [(prob_sum t u).tsum_eq] at a
  have b : energy q j m = (m:ℝ)/j * prob q j m ^ 2 := by
    rw [energy,prob]
    field_simp
  rw [b]
  exact mul_le_mul (div_le_self (by positivity) (by exact_mod_cast u))
    (sq_le (prob_nonneg t.pos _ _) a) (by positivity) (by positivity)

public theorem endpoint_limit (t : q.Prime) (j : ℕ) :
    Tendsto (fun x ↦ mode q x j) (𝓝[<] 1) (𝓝 (mode q 1 j)) := by
  rcases Nat.eq_zero_or_pos j with rfl|u
  · simp [mode_zero]
  refine tendsto_tsum_of_dominated_convergence
    (f:=fun x m ↦ (x^2)^m*energy q j m) (mean_sum t u).summable (fun m ↦ ?_) ?_
  · exact (show ContinuousAt (fun x : ℝ ↦ (x^2)^m*energy q j m) 1
      by fun_prop).continuousWithinAt
  filter_upwards [left] with x h m
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (energy_nonneg _ _ _))]
  exact (mul_le_of_le_one_left (energy_nonneg _ _ _) (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ h.1.le h.2.le))).trans (energy_first t u m)

public theorem contact_decay (t : q.Prime) (u : 0 < j) :
    mode q 1 j ≤ factorBound q / Real.sqrt j :=
  le_of_tendsto (endpoint_limit t j) (left.mono fun _ h ↦ decay t h u)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
