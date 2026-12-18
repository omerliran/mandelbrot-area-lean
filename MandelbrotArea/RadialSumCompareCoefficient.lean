module

public import MandelbrotArea.RadialSumCompareResidual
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
# Relative accuracy at every fixed multiple of the first nonzero inverse order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def factor (q : ℕ) := (q:ℂ)^5 / (2*(π:ℂ)*Forward.choose q)

public lemma actual_eq (q r : ℕ) : Hyper.actual q r = factor q * Band.total q r := by
  rw [Hyper.actual,factor,Band.total,Deform.test]
  have i : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp
  ring

public lemma target_eq (t : 0 < q) (r : ℕ) :
    Hyper.target q r = factor q * Band.center q r := by
  have h : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne'
  have i : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a : (q:ℂ)+r ≠ 0 := by rw [←Nat.cast_add];exact_mod_cast (Nat.add_pos_left t r).ne'
  have e : (Forward.choose q:ℂ) ≠ 0 := by exact_mod_cast (choose_pos _).ne'
  rw [Hyper.target,Hyper.coefficient,factor,Band.center,Band.multiplier,mul_one,
    Rotation.scale,scale_power t,show (↑(q+r-1):ℂ)+1=↑(q+r) by
      exact_mod_cast Nat.sub_add_cancel (Nat.add_pos_left t r),Band.extraction]
  push_cast
  field_simp

public theorem relative_bound (t : Frame q r) (l : q+r ≤ L*q) :
    ‖Hyper.gap q r‖ ≤
      2500 * (q:ℝ)^(4*L+4) * (↑(q+r):ℝ)^12 * discount (q+r) q * Hyper.coefficient q r := by
  rw [Hyper.gap,actual_eq,target_eq t.pos,←mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (sum_bound t l) (norm_nonneg _)).trans_eq ?_
  rw [factor,norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (choose_pos _).le,cost,Hyper.coefficient,pow_add]
  have := choose_pos q
  have h : (q:ℝ) ≠ 0 := by exact_mod_cast t.pos.ne'
  have u : (q:ℝ)+r ≠ 0 := by rw [←Nat.cast_add];exact_mod_cast t.total.ne'
  rw [Nat.cast_add]
  field_simp
  ring

public lemma discount_mul (t : 0 < q) (p : q ≤ m) (l : m ≤ L*q) :
    discount m q ≤ Real.exp (-1 / (18*(L:ℝ)^2))^q := by
  have a : (m:ℝ) ≤ L*q := by exact_mod_cast l
  have b := t.trans_le p
  have c := Nat.pos_of_mul_pos_right (b.trans_le l)
  rw [discount,←Real.exp_nat_mul,Real.exp_le_exp]
  field_simp
  nlinarith only [pow_le_pow_left₀ (by positivity) a 2]

@[expose] public def drop (L q : ℕ) : ℝ :=
  (2500*(L:ℝ)^12)*(q:ℝ)^(4*L+16)*Real.exp (-1/(18*(L:ℝ)^2))^q

public lemma drop_nonneg (L q : ℕ) : 0 ≤ drop L q := by unfold drop;positivity

public theorem drop_limit (L : ℕ) (e : 0 < L) : Tendsto (drop L) atTop (𝓝 0) := by
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one (4*L+16)
    (Real.exp_pos (-1/(18*(L:ℝ)^2))).le (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by norm_num) (by positivity)))).const_mul (2500*(L:ℝ)^12)
  rw [mul_zero] at y
  unfold drop
  simpa only [mul_assoc] using y

public theorem coefficient_bound (t : Frame q r) (l : q+r ≤ L*q) :
    ‖Hyper.gap q r‖ ≤ drop L q * Hyper.coefficient q r := by
  refine (relative_bound t l).trans (mul_le_mul_of_nonneg_right ?_
    (Hyper.coefficient_pos t.pos r).le)
  have a : (↑(q+r):ℝ) ≤ L*q := by exact_mod_cast l
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 12)
      (by positivity : 0 ≤ 2500 * (q:ℝ)^(4*L+4)))
    (discount_mul t.pos (Nat.le_add_right _ _) l)
    (discount_pos _ _).le (by positivity)).trans_eq ?_
  rw [drop,pow_add,pow_add]
  ring

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
