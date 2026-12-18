module

public import MandelbrotArea.RadialSumForwardSupport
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
# Exact non-vanishing on the squarefree boundary of the inverse response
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

@[expose] public def radicalValue (n k : ℕ) : ℝ :=
  ((2+2*(k:ℝ))^n - (2+k:ℝ)^n) / (k*2^(n*k):ℝ)

public lemma radical_pos (u : 0 < k) (t : 0 < n) : 0 < radicalValue n k := by
  unfold radicalValue
  have v : (0:ℝ) < k := by exact_mod_cast u
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by positivity) t.ne'))
    (by positivity)

public theorem extreme_value (u : 0 < k) (t : Squarefree n) :
    combined (n-1) (n*n) k = ((radicalValue n (n*k)^2:ℝ):ℂ) := by
  have e := Nat.pos_of_ne_zero t.ne_zero
  rw [extreme u e,channel,Nat.mul_div_cancel_left _ e,mul_assoc n n k,
    short_wall e (Nat.mul_pos e u)]
  have v : conj (mu n) = mu n := by simp [mu]
  have b : (radicalValue n (n*k):ℂ) =
      ((2+2*(↑(n*k):ℂ))^n-(2+↑(n*k):ℂ)^n) / (↑(n*k)*2^(n*(n*k)):ℂ) := by
    unfold radicalValue
    push_cast
    rfl
  rw [←b,map_mul,v,Complex.conj_ofReal,Complex.ofReal_pow,mul_mul_mul_comm,←sq,mu_square t,one_mul,sq]

public lemma outer_zero (y : 1 < n) (z : ℂ) : Deform.boundary (n-1) (n*n) z = 0 := by
  refine Finset.sum_eq_zero fun p l ↦ ?_
  have u : n-1+1 < p*(n*n/p) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors l),Nat.sub_add_cancel (by omega)]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left y (show 0 < n by omega)
  rw [Deform.polar_support p u,mul_zero,mul_zero]

public theorem extreme_sum (y : 1 < n) (t : Squarefree n) (d : Inside a) :
    HasSum (fun k : ℕ ↦ (‖a‖^2)^(n*n*k) * k * radicalValue n (n*k)^2)
      ((Deform.moment (n*n) (inverseMoment (n-1)) a 1).re /
        (Rotation.weight (n*n) * (-π/(n:ℝ)))) := by
  have e := Deform.group_sum (n-1) (n*n) d (norm_one (α:=ℂ))
  rw [outer_zero y,sub_zero,argument_one,Rotation.scale,show (↑(n-1):ℂ)+1=n by
    exact_mod_cast Nat.sub_add_cancel (show 0 < n by omega)] at e
  have b := Rotation.weight_pos (n*n)
  have l : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : Rotation.weight (n*n) * (-π/(n:ℝ)) ≠ 0 :=
    mul_ne_zero b.ne' (div_ne_zero (neg_ne_zero.mpr Real.pi_pos.ne') l.ne')
  refine ((Complex.hasSum_re e).div_const _).congr_fun fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl|u
  · simp
  rw [extreme_value u t]
  have v : (↑(Rotation.weight (n*n)) * (-↑π / ↑n) *
      (↑(‖a‖^2) ^ (n*n*k) * ↑k * (↑(radicalValue n (n*k)^2):ℂ))) =
      ((↑(Rotation.weight (n*n) * (-π/(n:ℝ)) *
        ((‖a‖^2)^(n*n*k) * k * radicalValue n (n*k)^2)):ℂ)) := by push_cast; rfl
  rw [v,Complex.ofReal_re,mul_div_cancel_left₀ _ h]

public theorem strict_negative (y : 1 < n) (t : Squarefree n) (d : Inside a) :
    (Deform.moment (n*n) (inverseMoment (n-1)) a 1).re < 0 := by
  have b := extreme_sum y t d
  have l := norm_pos_iff.mpr d.1
  have e := radical_pos (k:=n*1) (by omega) (by omega : 0 < n)
  have p := b.summable.tsum_pos (fun i ↦ by positivity) 1 (by positivity)
  rw [b.tsum_eq] at p
  have g := Rotation.weight_pos (n*n)
  have r : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have x : Rotation.weight (n*n) * (-π/(n:ℝ)) < 0 :=
    mul_neg_of_pos_of_neg g (div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) r)
  exact (div_pos_iff.mp p).resolve_left (fun i ↦ x.not_ge i.2.le) |>.1

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
