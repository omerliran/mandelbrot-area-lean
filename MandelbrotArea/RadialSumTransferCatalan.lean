module

public import MandelbrotArea.RadialSumTransferAttracting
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
# A binomial trace formula across the first complete band of inverse orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

variable (M : Motion n)

public lemma local_value :
    (fun z ↦ small M 1 (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ (2:ℂ)^n * z^n := by
  filter_upwards [M.fixed_parameter,continuousAt_id.eventually_ne
    (by norm_num : (0:ℂ) ≠ 1)] with z h e
  have a := sub_ne_zero.mpr (Ne.symm (show z ≠ 1 from e))
  rw [small,Post.mark,Post.ratioAt,h,mul_one,mul_assoc z,mul_inv_cancel₀ a,mul_one,mul_pow]

public theorem local_coeff (e : n ≤ m) :
    (m:ℂ) * coeff (small M 1) m = (2:ℂ)^n * n * ((m-1+(m-n)).choose (m-n):ℂ) := by
  have t := M.pos
  have h : AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 := analyticAt_const.fun_sub analyticAt_id
  have d : (1:ℂ)-0 ≠ 0 := by norm_num
  have a := Reversion.invert h d (small_analytic M 1) (local_value M) (m-1)
  rw [show (↑(m-1):ℂ)+1=m by exact_mod_cast Nat.sub_add_cancel (t.trans_le e),
    Nat.sub_add_cancel (t.trans_le e)] at a
  have y := (h.fun_inv d).fun_pow m
  have v : (fun z : ℂ ↦ deriv (fun z ↦ (2:ℂ)^n * z^n) z * (1-z)⁻¹^m)
      = fun z ↦ ((2:ℂ)^n*n) * (z^(n-1) * (1-z)⁻¹^m) := by
    funext z
    rw [(((hasDerivAt_id' z).fun_pow n).const_mul ((2:ℂ)^n)).deriv]
    ring
  have b := Reversion.binomial (m-1) (m-n)
  rw [Nat.sub_add_cancel (t.trans_le e)] at b
  have w : AnalyticAt ℂ (fun z : ℂ ↦ z^(n-1) * (1-z)⁻¹^m) 0 := (analyticAt_id.fun_pow _).fun_mul y
  rw [a,v,Reversion.scale w,
    coeff_shift y,ite_eq_left (by omega : n-1 ≤ m-1),show m-1-(n-1)=m-n by omega,b]

public theorem first_band (t : 0 < n) (e : n ≤ m) (v : 3*m < 2^n) (h : m < 2*n) :
    (m:ℂ) * closed 1 n m = (2:ℂ)^n * n * ((m-1+(m-n)).choose (m-n):ℂ) := by
  obtain ⟨N⟩ := has_motion t
  rw [first N (t.trans_le e) v h,local_coeff N e]

public theorem closed_form (t : 0 < n) (e : n ≤ m) (v : 3*m < 2^n) (h : m < 2*n) :
    closed 1 n m = (2:ℂ)^n * n * ((m-1+(m-n)).choose (m-n):ℂ) / m := by
  rw [eq_div_iff (by exact_mod_cast (t.trans_le e).ne' : (m:ℂ) ≠ 0),mul_comm]
  exact first_band t e v h

public theorem one_short (t : 0 < n) (e : n ≤ m) (v : 3*m < 2^n) (h : m < 2*n) :
    Rotation.short (m-1) n n =
      (2:ℂ)^n * ((m-1+(m-n)).choose (m-n):ℂ) -
        (m:ℂ)*closed 2 n m / (n*2^n) := by
  obtain ⟨N⟩ := has_motion t
  have b := short_formula N (t.trans_le e) v one_pos
  rw [mul_one,Nat.cast_one,one_add_one_eq_two,closed_form t e v h] at b
  have a : (m:ℂ) ≠ 0 := by exact_mod_cast (t.trans_le e).ne'
  have i : (n:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  rw [b]
  field_simp

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
