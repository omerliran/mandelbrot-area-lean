module

public import MandelbrotArea.RadialSumCompareCoefficient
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
# A fourth-root band parameter and its exponential domination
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

@[expose] public def width (q : ℕ) := Nat.sqrt (Nat.sqrt q)

public lemma width_pos (t : 0 < q) : 0 < width q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr t)

public lemma width_four (q : ℕ) : width q ^ 4 ≤ q := by
  rw [show 4=2*2 by decide,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.sqrt_le' (Nat.sqrt q)) 2).trans (Nat.sqrt_le' q)

public lemma width_two (q : ℕ) : width q ^ 2 ≤ q := by
  rcases Nat.eq_zero_or_pos q with rfl|t
  · simp [width]
  exact (Nat.pow_le_pow_right (width_pos t) (by decide : 2 ≤ 4)).trans (width_four q)

public lemma width_le (_t : 0 < q) : width q ≤ q :=
  (Nat.le_self_pow (by decide : 2≠0) (width q)).trans (width_two q)

public lemma width_above (t : 0 < q) : q ≤ 16 * width q^4 := by
  have y := Nat.lt_succ_sqrt' (Nat.sqrt q)
  have u := width_pos t
  have b := (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left y 2)
  change q ≤ ((width q + 1)^2)^2 at b
  rw [←pow_mul] at b
  exact (b.trans (Nat.pow_le_pow_left (show width q+1 ≤ 2*width q by omega) 4)).trans_eq
    (by rw [mul_pow];rfl)

public theorem width_limit : Tendsto width atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [eventually_ge_atTop ((n*n)*(n*n))] with q y
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr y)

public lemma exponential : ∀ᶠ q : ℕ in atTop, (q:ℝ) ≤ Real.exp ((width q:ℝ)/3000) := by
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (Real.exp_pos (-(1:ℝ)/3000)).le (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul (16:ℝ)
  rw [mul_zero] at y
  filter_upwards [eventually_gt_atTop (0:ℕ),
    width_limit.eventually (y.eventually_lt_const zero_lt_one)] with q t b
  refine (show (q:ℝ) ≤ 16*(width q:ℝ)^4 by exact_mod_cast width_above t).trans ?_
  rw [←Real.exp_nat_mul,show (width q:ℝ)*(-1/3000) = -(width q/3000:ℝ) by ring,
    Real.exp_neg,←mul_assoc,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at b
  exact b.le

public lemma exponential_bound (t : 0 < q) (e : (q:ℝ) ≤ Real.exp ((width q:ℝ)/3000)) :
    (q:ℝ)^(8*width q+29) * Real.exp (-1/(18*(↑(2*width q):ℝ)^2))^q ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_one_iff]
  push_cast
  have h : (1:ℝ) ≤ (width q:ℝ) := by exact_mod_cast width_pos t
  have d : (width q:ℝ)^4 ≤ (q:ℝ) := by exact_mod_cast width_four q
  have a := width_pos t
  field_simp
  linarith only [d,pow_le_pow_right₀ h (by decide : 3 ≤ 4),pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) (width q)) 4]

public lemma drop_le (t : 0 < q) (e : (q:ℝ) ≤ Real.exp ((width q:ℝ)/3000)) :
    drop (2*width q) q ≤ (2500*2^12)/(q:ℝ) := by
  rw [le_div_iff₀ (by positivity),drop]
  have y : (↑(2*width q):ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 (width_le t)
  have u := pow_le_pow_left₀ (by positivity) y 12
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (by norm_num : 0 ≤ (2500:ℝ)))
    (by positivity)) (by positivity)) (by positivity)).trans ?_
  have b := mul_le_mul_of_nonneg_left (exponential_bound t e)
    (by positivity : 0 ≤ (2500:ℝ)*2^12)
  rw [mul_one] at b
  refine le_trans (le_of_eq ?_) b
  rw [show 4*(2*width q)+16=8*width q+16 by omega,pow_add,pow_add (q:ℝ),mul_pow]
  ring

public theorem widening : Tendsto (fun q ↦ drop (2*width q) q) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun q ↦ drop_nonneg _ _) ?_
    ((tendsto_const_nhds (x:=(2500:ℝ)*2^12)).div_atTop (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop))
  filter_upwards [eventually_gt_atTop (0:ℕ),exponential] with q t e
  exact drop_le t e

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
