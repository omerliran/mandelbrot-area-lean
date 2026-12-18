module

public import MandelbrotArea.RadialSumForwardBranches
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
# Return-order coefficients of powers of every moving multiplier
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

open LogMean Gap

variable (M : Motion n)

public lemma small_leading (p : ℕ) :
    coeff (small M (p+1)) n = if p=0 then (2:ℂ)^n else 0 := by
  have e : small M (p+1) =
      fun c ↦ c^(n*(p+1)) * (2 * Post.ratioAt M c)^(n*(p+1)) := by
    funext c
    rw [small,Post.mark,←mul_pow,mul_left_comm]
  have y : AnalyticAt ℂ (fun c ↦ (2*Post.ratioAt M c)^(n*(p+1))) 0 :=
    (analyticAt_const.fun_mul (Post.ratio_analytic M)).fun_pow _
  rw [e,coeff_shift y]
  rcases Nat.eq_zero_or_pos p with rfl|u
  · simp [Reversion.zero,Post.ratio_zero]
  have b := Nat.mul_pos M.pos u
  rw [ite_eq_right u.ne',ite_eq_right (show ¬n*(p+1) ≤ n by rw [Nat.mul_add,Nat.mul_one]; omega)]

public theorem positive_leading (u : p+1 < 2^n) :
    coeff (positive M (p+1)) n = growth (p+1)^n - growth p^n := by
  have y := coeff_congr (recurrence M u) n
  have d := positive_analytic M (p+1)
  have e := small_analytic M (p+1)
  rw [coeff_add (d.fun_add e) (diagonal_analytic _ _),coeff_add d e,leading M.pos u,
    leading M.pos (show p < 2^n by omega),ite_eq_right (show p+1 ≠ 0 by omega),small_leading] at y
  rcases Nat.eq_zero_or_pos p with rfl|l
  · rw [ite_eq_left rfl,ite_eq_left rfl,add_zero] at y
    rw [show growth 0 = 2 by norm_num [growth]]
    exact eq_sub_of_add_eq y
  rw [ite_eq_right l.ne',ite_eq_right l.ne',add_zero] at y
  exact eq_sub_of_add_eq y

@[expose] public def normalized (z c : ℂ) := eigen M z c / (2:ℂ)^n

public lemma normalized_zero (e : z ∈ phases n) : normalized M z 0 = 1 := by
  rw [normalized,eigen_zero M e,div_self (pow_ne_zero _ (by norm_num))]

public lemma normalized_analytic (e : z ∈ phases n) : AnalyticAt ℂ (normalized M z) 0 :=
  (eigen_analytic M e).div_const

@[expose] public def model (n : ℕ) (u : ℂ) := (2-2*u)^n-(2-u)^n

public theorem scaled (u : p < 2^n) :
    coeff (fun c ↦ ∑ z ∈ phases n, normalized M z c ^ p) n = model n p := by
  rcases p with _|p
  · have d := M.pos.ne'
    simp [model,coeff,iteratedDeriv_const,ite_eq_right d]
  have e : (fun c ↦ ∑ z ∈ phases n, normalized M z c ^ (p+1)) =
      fun c ↦ (((2:ℂ)^n)^(p+1))⁻¹ * positive M (p+1) c := by
    funext c
    simp only [normalized,mul_pow,inv_pow,positive,div_eq_mul_inv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e,Reversion.scale (positive_analytic M (p+1)),positive_leading M u,model,
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (pow_ne_zero _ (by norm_num))),
    pow_right_comm (2:ℂ) n,mul_sub,←mul_pow,←mul_pow,growth,growth]
  push_cast
  rw [pow_succ (2:ℂ) (p+1)]
  congr 2 <;> ring

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
