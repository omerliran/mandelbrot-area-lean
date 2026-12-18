module

public import MandelbrotArea.RadialSumCompareRadius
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
# Uniform fifth-power tail control outside the expanding band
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

public lemma far_decay (t : Ready q) (e : width q * q ≤ r) :
    Real.exp (-40*(r:ℝ)/width q) ≤ 1/(r:ℝ)^20 := by
  have a := width_pos t.pos
  have h := (Nat.mul_pos a t.pos).trans_le e
  have y : (width q:ℝ)^2 ≤ (r:ℝ) := by
    exact_mod_cast (width_two q).trans ((Nat.le_mul_of_pos_left q a).trans e)
  have u : (r:ℝ)/width q ≤ Real.exp (r/width q) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have b : (r:ℝ) ≤ ((r:ℝ)/width q)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left y (by positivity)).trans_eq (by ring)
  have c := pow_le_pow_left₀ (by positivity)
    (b.trans (pow_le_pow_left₀ (by positivity) u 2)) 20
  rw [show -40*(r:ℝ)/width q = -((↑(2*20:ℕ):ℝ)*(r/width q)) by push_cast;ring,
    Real.exp_neg,Real.exp_nat_mul,pow_mul,one_div]
  exact inv_anti₀ (by positivity) c

public lemma far_ratio (t : Ready q) (e : width q * q ≤ r) (h : ‖b‖ ≤ domain q) :
    Disk.rate q^(q+r)*‖b‖^r ≤ 1/(r:ℝ)^20 := by
  have a := width_pos t.pos
  have y : (width q:ℝ)*q ≤ r := by exact_mod_cast e
  have d : Disk.rate q ≤ Real.exp 16 := t.rate_le.trans
    ((by norm_num : (17:ℝ) = 16+1).trans_le (Real.add_one_le_exp _))
  have := Disk.rate_pos t.pos
  rw [pow_add,mul_assoc,←mul_pow,mul_comm (Disk.rate q) ‖b‖]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) d q)
    (pow_le_pow_left₀ (by positivity) (allowed t.pos h) r) (by positivity)
    (by positivity)).trans (le_trans ?_ (far_decay t e))
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith

public lemma choose_one (q : ℕ) : 1 ≤ Forward.choose q := by
  rw [Forward.choose]
  exact Nat.one_le_cast.mpr (Nat.choose_pos (by omega))

public lemma coarse (t : 0 < q) (r : ℕ) :
    Hyper.coefficient q r ≤ 16^(q+r) := by
  have y : (q:ℝ)/(q+r) ≤ 1 := (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity))
  have := choose_pos q
  have := Band.A_pos q r
  have := Band.D_pos q r
  rw [Hyper.coefficient]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) y).trans
    (div_le_self (by positivity) (choose_one q))) (Band.D_pos _ _).le).trans ?_
  rw [←main_fixed]
  exact (mul_le_mul (main_four t r) (Band.fixed_bound _ _) (positive_fixed _ _).le
    (by positivity)).trans_eq (by rw [←mul_pow];norm_num)

@[expose] public def price : ℝ := 452 * 2^10

public lemma price_pos : 0 < price := by unfold price;norm_num

public lemma actual_bound (t : Ready q) (e : width q * q ≤ r) (h : ‖b‖ ≤ domain q) :
    ‖Hyper.actual q r * b^r‖ ≤ price * (1/(r:ℝ)^5) := by
  have a := (Nat.le_mul_of_pos_left q (width_pos t.pos)).trans e
  have y : (q:ℝ) ≤ r := by exact_mod_cast a
  have u : (↑(q+r):ℝ) ≤ 2*r := by push_cast;linarith
  have w := t.pos.trans_le a
  have := Disk.rate_pos t.pos
  have g := Hyper.actual_bound t.prime r
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (g.trans (div_le_self (by positivity) (choose_one q)))
    (by positivity)).trans ?_
  rw [mul_assoc (452 * _ * _)]
  have l : 452*(q:ℝ)^5*(↑(q+r):ℝ)^10 ≤ 452*(r:ℝ)^5*(2*(r:ℝ))^10 := by gcongr
  refine (mul_le_mul l (far_ratio t e h) (by positivity) (by positivity)).trans_eq ?_
  rw [price]
  field_simp

public lemma target_bound (t : Ready q) (e : width q * q ≤ r) (h : ‖b‖ ≤ domain q) :
    ‖Hyper.target q r * b^r‖ ≤ 1/(r:ℝ)^5 := by
  have a := t.pos.trans_le ((Nat.le_mul_of_pos_left q (width_pos t.pos)).trans e)
  have y := Hyper.coefficient_pos t.pos r
  rw [norm_mul,norm_pow,Hyper.target,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Rotation.weight_pos _).le,Real.norm_of_nonneg y.le]
  refine (mul_le_mul_of_nonneg_right (((mul_le_of_le_one_left y.le (Rotation.weight_bound q)).trans
    (coarse t.pos r)).trans (pow_le_pow_left₀ (by positivity) (Disk.rate_lower t.pos) _))
    (by positivity)).trans ((far_ratio t e h).trans ?_)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast a) (by decide))

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
