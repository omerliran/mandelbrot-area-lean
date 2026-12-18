module

public import MandelbrotArea.RadialSumForwardAutocorrelation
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
# A sharp quadratic support bound for the inverse moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open LogMean Rotation Deform
variable {r s : ℕ} {v : ℂ}

public lemma inactive (e : r ∈ n.divisors) (u : 0 < k) (t : j+1 < r) :
    channel j n k r = 0 := by
  have d := Nat.dvd_of_mem_divisors e
  rw [channel,short_zero (dvd_mul_of_dvd_left d k)
    (Nat.mul_pos (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2) u) t,mul_zero]

public theorem quadratic (h : (j+1)^2 < n) (u : 0 < k) :
    combined j n k = 0 := by
  rw [autocorrelation]
  refine Finset.sum_eq_zero fun r l ↦ Finset.sum_eq_zero fun s e ↦ ?_
  split
  next y =>
    by_cases a : j+1 < r
    · rw [inactive l u a,zero_mul]
    by_cases b : j+1 < s
    · rw [inactive e u b,map_zero,mul_zero]
    rw [sq] at h
    exact False.elim (h.not_ge ((Nat.le_of_dvd (Nat.mul_pos (divisor_pos l) (divisor_pos e)) y).trans
      (Nat.mul_le_mul (Nat.not_lt.mp a) (Nat.not_lt.mp b))))
  rfl

public theorem sharp_support (t : Inside a) (y : ‖v‖ = 1) (h : (j+1)^2 < n) :
    Deform.moment n (inverseMoment j) a v = 0 := by
  have b : j+1 < n := lt_of_le_of_lt (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)) h
  have e : Deform.boundary j n (argument a v) = 0 := by
    refine Finset.sum_eq_zero fun p l ↦ ?_
    have u : j+1 < p*(n/p) := by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors l)]
    rw [Deform.polar_support p u,mul_zero,mul_zero]
  have z := group_sum j n t y
  rw [e,sub_zero] at z
  refine z.unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with rfl|l
  · simp
  rw [quadratic h l,mul_zero,mul_zero]

public theorem evaluation (j : ℕ) (t : Inside a) (u : ‖v‖ = 1) :
    HasSum (fun n ↦ Deform.moment n (inverseMoment j) a v)
      (∑ n ∈ Finset.range ((j+1)^2+1), Deform.result j n (argument a v)) := by
  rw [Finset.sum_congr rfl (fun n _ ↦ (Deform.result_eq j n t u).symm)]
  exact hasSum_sum_of_ne_finset_zero fun _ e ↦
    sharp_support t u (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))

public theorem extreme (u : 0 < k) (t : 0 < n) :
    combined (n-1) (n*n) k =
      channel (n-1) (n*n) k n * conj (channel (n-1) (n*n) k n) := by
  have e : n ∈ (n*n).divisors := Nat.mem_divisors.mpr
    ⟨dvd_mul_left _ _,(Nat.mul_pos t t).ne'⟩
  have b (r s : ℕ) (l : r ∈ (n*n).divisors) (v : s ∈ (n*n).divisors)
      (d : n*n ∣ r*s) (w : r ≠ n ∨ s ≠ n) :
      channel (n-1) (n*n) k r * conj (channel (n-1) (n*n) k s) = 0 := by
    by_cases a : n < r
    · rw [inactive l u (by omega : n-1+1 < r),zero_mul]
    by_cases i : n < s
    · rw [inactive v u (by omega : n-1+1 < s),map_zero,mul_zero]
    have y := Nat.le_of_dvd (Nat.mul_pos (divisor_pos l) (divisor_pos v)) d
    rcases w with g|g
    · exact False.elim ((Nat.mul_lt_mul_of_lt_of_le (by omega : r < n)
        (Nat.not_lt.mp i) t).not_ge y)
    exact False.elim ((Nat.mul_lt_mul_of_le_of_lt (Nat.not_lt.mp a)
      (by omega : s < n) t).not_ge y)
  rw [autocorrelation,Finset.sum_eq_single_of_mem n e,Finset.sum_eq_single_of_mem n e,
    ite_eq_left (dvd_refl _)]
  · intro s l d
    split
    next y => exact b _ _ e l y (.inr d)
    rfl
  intro r l d
  refine Finset.sum_eq_zero fun s v ↦ ?_
  split
  next y => exact b _ _ l v y (.inl d)
  rfl

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
