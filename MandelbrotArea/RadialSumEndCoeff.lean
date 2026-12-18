module

public import MandelbrotArea.RadialSumEndRoot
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
# Coefficients of powers of the two algebraic branches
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

@[expose] public def low (q : ℕ) (z : ℂ) := W (4*z)^q
@[expose] public def high (q : ℕ) (z : ℂ) := J (4*z)^q

public lemma low_analytic (h : ‖z‖ < 1/4) (q : ℕ) : AnalyticAt ℂ (low q) z := by
  have y : ‖4*z‖ < 1 := by rw [norm_mul,Complex.norm_ofNat];linarith
  exact ((W_analytic y).comp (analyticAt_const.fun_mul analyticAt_id)).fun_pow q

public lemma high_analytic (h : ‖z‖ < 1/4) (q : ℕ) : AnalyticAt ℂ (high q) z := by
  have y : ‖4*z‖ < 1 := by rw [norm_mul,Complex.norm_ofNat];linarith
  exact ((J_analytic y).comp (analyticAt_const.fun_mul analyticAt_id)).fun_pow q

public lemma invert_low : (fun z ↦ W (4*(z*(1-z)))) =ᶠ[𝓝 0] fun z ↦ 2*z := by
  have h : Tendsto (fun z : ℂ ↦ 2*z) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ 2*z) 0 by fun_prop).tendsto
  filter_upwards [h.eventually inverse] with z y
  rw [show (4:ℂ)*(z*(1-z))=2*z*(2-2*z) by ring]
  exact y

public lemma low_coeff (t : 0 < q) (y : 0 < m) :
    (m:ℂ) * coeff (low q) m =
      if q ≤ m then (2:ℂ)^q*q*((m-1+(m-q)).choose (m-q):ℂ) else 0 := by
  have l : (fun z ↦ low q (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ (2:ℂ)^q * z^q := by
    filter_upwards [invert_low] with z b
    rw [low,b,mul_pow]
  have h : AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 := analyticAt_const.fun_sub analyticAt_id
  have d : (1:ℂ)-0 ≠ 0 := by norm_num
  have a := Reversion.invert h d (low_analytic (by norm_num) _) l (m-1)
  rw [show (↑(m-1):ℂ)+1=m by exact_mod_cast Nat.sub_add_cancel y, Nat.sub_add_cancel y] at a
  have b := (h.fun_inv d).fun_pow m
  have v : (fun z : ℂ ↦ deriv (fun z ↦ (2:ℂ)^q * z^q) z * (1-z)⁻¹^m)
      = fun z ↦ ((2:ℂ)^q*q) * (z^(q-1) * (1-z)⁻¹^m) := by
    funext z
    rw [((hasDerivAt_pow q z).const_mul ((2:ℂ)^q)).deriv]
    ring
  have i := Reversion.binomial (m-1) (m-q)
  rw [Nat.sub_add_cancel y] at i
  have w : AnalyticAt ℂ (fun z : ℂ ↦ z^(q-1) * (1-z)⁻¹^m) 0 := (analyticAt_id.fun_pow _).fun_mul b
  rw [a,v,Reversion.scale w,coeff_shift b,show m-1-(q-1)=m-q by omega,i]
  simp only [show q-1 ≤ m-1 ↔ q ≤ m by omega]
  split <;> simp

public lemma high_coeff (t : 0 < q) (m : ℕ) :
    (↑(m+q):ℂ) * coeff (high q) (m+q) =
      -((2:ℂ)^q*q)*((m+(m+q-1)).choose (m+q-1):ℂ) := by
  have l : (fun z ↦ high q (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ (2:ℂ)^q * (1-z)^q := by
    filter_upwards [invert_low] with z b
    rw [high,←mul_pow]
    congr 1
    rw [J]
    rw [W] at b
    linear_combination -b
  have h : AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 := analyticAt_const.fun_sub analyticAt_id
  have d : (1:ℂ)-0 ≠ 0 := by norm_num
  have a := Reversion.invert h d (high_analytic (by norm_num) _) l (m+q-1)
  have e : 1 ≤ m+q := by omega
  rw [show (↑(m+q-1):ℂ)+1=↑(m+q) by exact_mod_cast Nat.sub_add_cancel e,
    Nat.sub_add_cancel e] at a
  have v : (fun z : ℂ ↦ deriv (fun z ↦ (2:ℂ)^q * (1-z)^q) z * (1-z)⁻¹^(m+q))
      = fun z ↦ -((2:ℂ)^q*q) * (1-z)⁻¹^(m+1) := by
    funext z
    rw [((((hasDerivAt_id' z).const_sub 1).fun_pow q).const_mul ((2:ℂ)^q)).deriv,
      show m+q=m+1+(q-1) by omega,pow_add]
    by_cases b : 1-z = 0
    · simp [b]
    have g := pow_ne_zero (q-1) b
    rw [inv_pow (1-z) (q-1)]
    field_simp
  rw [a,v,Reversion.scale ((h.fun_inv d).fun_pow _),Reversion.binomial]

public lemma low_quiet (h : m < q) : (m:ℂ) * coeff (low q) m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl|y
  · simp
  rw [low_coeff (by omega) y,ite_eq_right h.not_ge]

public lemma low_band (t : 0 < q) (r : ℕ) :
    (↑(q+r):ℂ)*coeff (low q) (q+r) = (2:ℂ)^q*q*Band.D q r := by
  rw [low_coeff t (by omega),ite_eq_left (by omega : q ≤ q+r),Nat.add_sub_cancel_left,Band.D_eq]
  push_cast
  rfl

public lemma high_band (t : 0 < q) (r : ℕ) :
    coeff (high q) (q+r+q) = -((2:ℂ)^q*q)*(Band.A q r:ℂ) / ↑(q+r) := by
  let m := q+r
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  have b : (↑(m+q):ℂ) ≠ 0 := by exact_mod_cast (show m+q ≠ 0 by omega)
  have c : (m:ℂ) ≠ 0 := by exact_mod_cast (show q+r ≠ 0 by omega)
  have y := Nat.choose_succ_right_eq (m+(m+q-1)) (m-1)
  have d : m = q+r := rfl
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega),show m+(m+q-1)-(m-1)=m+q by omega] at y
  have e := Nat.choose_symm (show m ≤ m+(m+q-1) by omega)
  rw [Nat.add_sub_cancel_left] at e
  have g : (((m+(m+q-1)).choose m):ℂ)*m = ((m+(m+q-1)).choose (m-1):ℂ)*↑(m+q) := by
    exact_mod_cast y
  trans (-(2^q*q)*((m+(m+q-1)).choose m:ℂ) / ↑(m+q))
  · rw [eq_div_iff b,mul_comm,←e]
    exact high_coeff t m
  rw [Band.A,show q+2*(q+r-1)+1=m+(m+q-1) by omega,←d,Complex.ofReal_natCast]
  rw [div_eq_div_iff b c,mul_assoc,mul_assoc,g]

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
