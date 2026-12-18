module

public import MandelbrotArea.RadialSumCompareRatio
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
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exponential gap between the two binomial scales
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

@[expose] public def discount (m q : ℕ) := Real.exp (-((q:ℝ)^3)/(18*m^2))

public lemma discount_pos (m q : ℕ) : 0 < discount m q := Real.exp_pos _

public lemma discount_bound (t : 0 < q) (y : q ≤ m) :
    Real.exp (premium m q) * Real.exp (-((q:ℝ)*(q-1))/(4*m)) ≤ 3 * discount m q := by
  have b : (q:ℝ) ≤ m := by exact_mod_cast y
  have := t.trans_le y
  rw [←Real.exp_add,premium,
    show (q:ℝ)*(q+1)/(4*m)-q^3/(18*m^2) + -(q*(q-1))/(4*m) =
      q/(2*m) + -(q^3)/(18*m^2) by ring,Real.exp_add,discount]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (Real.exp_le_exp.mpr (show (q:ℝ)/(2*m) ≤ 1 by field_simp;linarith)).trans ?_
  linarith only [Real.exp_one_lt_d9]

public lemma gaussian_le (m q : ℕ) :
    gaussian m q ≤ Real.exp (-((q:ℝ)*(q-1))/(4*m)) := by
  rw [gaussian,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) q]) (by positivity)

public theorem contrast (t : 0 < q) (r : ℕ) :
    stair (q+r) 0 * Real.exp (-((q:ℝ)*(q-1))/(4*↑(q+r))) ≤
      9 * Band.fixed q r * discount (q+r) q := by
  have y := Nat.le_add_right q r
  refine (mul_le_mul_of_nonneg_right (rise_gaussian (t.trans_le y) y)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul (rise_bound t r) (discount_bound t y)
    (by positivity) (mul_nonneg (by norm_num) (positive_fixed _ _).le)).trans_eq (by ring)

public theorem head_discount (t : 0 < q) (r : ℕ) :
    stair (q+r) q ≤ 9 * Band.fixed q r * discount (q+r) q :=
  (stair_gaussian (by omega) (Nat.le_add_right q r)).trans (contrast t r)

public theorem high_discount (t : 4 ≤ q) (r : ℕ) :
    (4:ℝ)^(q+r) * gaussian (q+r) q ≤
      9 * ↑(q+r) * Band.fixed q r * discount (q+r) q := by
  have h : (4:ℝ)^(q+r) ≤ (↑(q+r):ℝ)*stair (q+r) 0 := by
    rw [stair_initial,←Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom _ (by omega : 4 ≤ q+r)).le
  refine (mul_le_mul h (gaussian_le _ _) (gaussian_pos _ _).le
    (mul_nonneg (by positivity) (stair_nonneg _ _))).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (contrast (by omega : 0 < q) r)
    (Nat.cast_nonneg _)).trans_eq (by ring)

public lemma main_four (t : 0 < q) (r : ℕ) : Band.main q r ≤ (4:ℝ)^(q+r) := by
  refine (stair_bounds t r).1.trans ((stair_antitone (by omega : 0 < q+r)
    (Nat.zero_le q)).trans ?_)
  rw [stair_initial,←Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast Nat.centralBinom_le_four_pow (q+r)

public lemma main_square (t : 0 < q) (r : ℕ) :
    Band.main q r ^ 2 ≤ 9 * (Band.A q r * Band.D q r) * discount (q+r) q := by
  rw [sq,←main_fixed]
  exact (mul_le_mul_of_nonneg_left ((stair_bounds t r).1.trans (head_discount t r))
    (positive_main _ _).le).trans_eq (by ring)

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
