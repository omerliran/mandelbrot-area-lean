module

public import MandelbrotArea.RadialSumEndCoeff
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# The two Fourier series with their cancellation at one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

public lemma eval_series (h : ∀ z : ℂ, ‖z‖ < 1/4 → AnalyticAt ℂ f z) (t : ‖w‖ < 1/4) :
    HasSum (fun k ↦ coeff f k * w^k) (f w) := by
  have g : AnalyticOnNhd ℂ f (ball 0 (1/4)) := fun z e ↦ h z (mem_ball_zero_iff.mp e)
  refine (Complex.hasSum_taylorSeries_on_ball g.differentiableOn
    (mem_ball_zero_iff.mpr t)).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

public lemma deriv_series' (h : ∀ z : ℂ, ‖z‖ < 1/4 → AnalyticAt ℂ f z) (t : ‖w‖ < 1/4) :
    HasSum (fun k : ℕ ↦ k * coeff f k * w^k) (w * deriv f w) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,Nat.cast_zero,zero_mul,zero_mul,sub_zero]
  refine ((eval_series (f:=deriv f) (fun z e ↦ (h z e).deriv) t).mul_left w).congr_fun fun k ↦ ?_
  rw [Nat.cast_succ,Reversion.diff,pow_succ]
  ring

public lemma inside (h : 0 < x) (b : x < 1) (e : ‖z‖ = 1) :
    ‖((x:ℂ)/4)*z‖ < 1/4 := by
  rw [norm_mul,e,mul_one,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h]
  linarith

@[expose] public def first (q : ℕ) (x : ℝ) (z : ℂ) :=
  (-(z^q)/((q:ℂ)*(x:ℂ)^q)) * ((x/4:ℂ)*z * deriv (low q) ((x/4:ℂ)*z))

@[expose] public def second (q : ℕ) (x : ℝ) (z : ℂ) :=
  high q ((x/4:ℂ)*z) - ((x:ℂ)*z)^q

@[expose] public def left (q : ℕ) (x : ℝ) (k : ℕ) :=
  if q ≤ k then
    -((↑(k-q):ℂ)*coeff (low q) (k-q) * (x/4:ℂ)^(k-q)) / ((q:ℂ)*(x:ℂ)^q)
  else 0

@[expose] public def right (q : ℕ) (x : ℝ) (k : ℕ) :=
  coeff (high q) k * (x/4:ℂ)^k - if q = k then (x:ℂ)^q else 0

public lemma first_series (q : ℕ) (h : 0 < x) (b : x < 1) (e : ‖z‖ = 1) :
    HasSum (fun k ↦ left q x k * z^k) (first q x z) := by
  apply (hasSum_nat_add_iff' q).mp
  rw [Finset.sum_eq_zero (fun k l ↦ by rw [left,ite_eq_right
    (Nat.not_le.mpr (Finset.mem_range.mp l)),zero_mul]),sub_zero]
  refine ((deriv_series' (f:=low q) (fun z t ↦ low_analytic t q)
    (inside h b e)).mul_left (-(z^q)/((q:ℂ)*(x:ℂ)^q))).congr_fun fun k ↦ ?_
  rw [left,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,pow_add,mul_pow]
  ring

public lemma second_series (q : ℕ) (h : 0 < x) (b : x < 1) (e : ‖z‖ = 1) :
    HasSum (fun k ↦ right q x k * z^k) (second q x z) := by
  refine ((eval_series (f:=high q) (fun z t ↦ high_analytic t q)
    (inside h b e)).sub (hasSum_ite_eq' q (((x:ℂ)*z)^q))).congr_fun fun k ↦ ?_
  rw [right,mul_pow ((x:ℂ)/4),sub_mul,mul_assoc]
  split
  · subst k
    rw [mul_pow]
  rw [zero_mul]

public lemma left_quiet (h : k < q+q) (x : ℝ) : left q x k = 0 := by
  rw [left]
  split
  · rw [low_quiet (by omega : k-q < q),zero_mul,neg_zero,zero_div]
  rfl

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
