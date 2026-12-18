module

public import MandelbrotArea.RadialSumLogPostSeries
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
# A regular recurrence after scaling the formal variable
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

local notation "cf" => PowerSeries.coeff

@[expose] public def pos (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => 1+c*pos c n^2

/-- The scaled squared-displacement coefficients, using r for z/c. -/
@[expose] public def factor (c r : ℂ) (n : ℕ) := (r+pos c n)^2/(2*pos c (n+1))

@[expose] public def jet (c r : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => jet c r n * factor c r n

@[expose] public def power (c r : ℂ) := PowerSeries.mk (jet c r)
@[expose] public def amplitude (n : ℕ) (c r : ℂ) := cf n (logEuler (power c r))

public lemma start (c r : ℂ) : PowerSeries.constantCoeff (power c r) = 1 := by
  rw [power,PowerSeries.constantCoeff_mk,jet]

public lemma scale_pos (c : ℂ) (n : ℕ) : point c 0 n = c * pos c n := by
  induction n with
  | zero => change (0:ℂ) = c * 0; ring
  | succ n ih =>
    rw [pos,point_step,quad,ih]
    ring

public lemma gap_step (a : c ≠ 0) (h : z^2+c=z) (n : ℕ) :
    gap c z (n+1) = gap c z n * (z+point c 0 n) := by
  by_cases t : z = 0
  · subst z
    norm_num at h
    exact False.elim (a h)
  rw [gap,gap,point_step,quad]
  field_simp
  linear_combination -h

public lemma ratio (a : c ≠ 0) (r : ℂ) (n : ℕ) :
    (c*r+point c 0 n)^2 / (2 * point c 0 (n+1)) = c * factor c r n := by
  rw [factor,scale_pos,scale_pos,← mul_add, mul_pow, mul_left_comm (2:ℂ) c,
    div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  field_simp

public lemma scaled_coeff (a : c ≠ 0) {r : ℂ} (h : (c*r)^2+c=c*r) (n : ℕ) :
    cf n (second c (c*r)) = c^n * jet c r n := by
  simp only [second,PowerSeries.coeff_mk]
  induction n with
  | zero =>
    rw [initial,jet,pow_zero,one_pow,one_mul,one_mul,Susceptibility.reciprocal]
    exact inv_one
  | succ n ih =>
    rw [gap_step a h,step,mul_pow,jet,pow_succ c,show c^n * c * (jet c r n * factor c r n) =
        (c^n * jet c r n)*(c * factor c r n) by ring,← ih,← ratio a]
    ring

public lemma amplitude_rec (c r : ℂ) (n : ℕ) :
    amplitude n c r = n * jet c r n -
      ∑ i ∈ Finset.range n, amplitude i c r * jet c r (n-i) := by
  unfold amplitude
  rw [logEuler_rec (start c r)]
  simp only [power,PowerSeries.coeff_mk]

public theorem scaled_log (a : c ≠ 0) {r : ℂ} (h : (c*r)^2+c=c*r) (n : ℕ) :
    cf n (logEuler (second c (c*r))) = c^n * amplitude n c r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [logEuler_rec (second_start c (c*r)),scaled_coeff a h,amplitude_rec c r n,
      mul_sub,mul_left_comm (n:ℂ),Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i t ↦ ?_
    rw [ih i (Finset.mem_range.mp t),scaled_coeff a h]
    calc
      _ = (c^i*c^(n-i)) * (amplitude i c r * jet c r (n-i)) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le (Finset.mem_range.mp t).le]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
