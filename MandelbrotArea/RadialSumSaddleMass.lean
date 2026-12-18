module

public import MandelbrotArea.RadialSumSaddleBounds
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
# An explicit polynomial envelope for the entire series
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Saddle

open Susceptibility Rotation Forward Transfer Deform Compare
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def amount (q : ℕ) (x : ℝ) := ∑' r, raw q r (location x)

public theorem amount_eq (t : 0 < q) (x : ℝ) :
    (amount q x:ℂ) = (Forward.choose q:ℂ) * (location x:ℂ)^q * Hyper.model q (location x) := by
  rw [amount,Complex.ofReal_tsum,Hyper.representation t,←tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  have a := Complex.ofReal_ne_zero.mpr (choose_pos q).ne'
  rw [raw,Hyper.coefficient]
  push_cast
  rw [pow_add]
  field_simp

public lemma small (h : x ∈ Ioo 0 1) : 16*location x < 1 := by
  linarith only [location_lt h]

public lemma raw_coarse (h : x ∈ Ioo 0 1) (t : 0 < q) (r : ℕ) :
    raw q r (location x) ≤ (16*location x)^r := by
  have y : (q:ℝ)/↑(q+r) ≤ 1 := (div_le_one (by positivity)).mpr
    (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) r])
  have a : Band.A q r * Band.D q r ≤ 16^(q+r) := by
    rw [←main_fixed]
    exact (mul_le_mul (main_four t r) (Band.fixed_bound _ _) (positive_fixed _ _).le
      (by positivity)).trans_eq (by rw [←mul_pow];norm_num)
  have := location_pos h
  have := Band.A_pos q r
  have := Band.D_pos q r
  rw [raw]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by positivity) y).trans a)
    (by positivity)).trans ?_
  rw [←mul_pow,pow_add]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (small h).le)

public lemma raw_sum (h : x ∈ Ioo 0 1) (t : 0 < q) :
    Summable (fun r ↦ raw q r (location x)) := by
  have := location_pos h
  exact Summable.of_nonneg_of_le (fun _ ↦ raw_nonneg _ _ (location_pos h).le)
    (raw_coarse h t) (summable_geometric_of_lt_one (by positivity) (small h))

public theorem lower (h : x ∈ Ioo 0 1) (t : 0 < q) :
    slope x ^ q / ((4/x)^4 * (q:ℝ)^4) ≤ amount q x := by
  have u := h.1
  let m := ⌊(q:ℝ)/x⌋₊
  have y : q ≤ m := Nat.le_floor (le_div_self (by positivity) h.1 h.2.le)
  obtain ⟨r,g⟩ := Nat.exists_eq_add_of_le y
  have a : (↑(q+r):ℝ) ≤ (q:ℝ)/x := by rw [←g];exact Nat.floor_le (by positivity)
  have b : (q:ℝ)/x < ↑(q+r)+1 := by rw [←g];exact Nat.lt_floor_add_one _
  refine le_trans ?_ ((raw_sum h t).le_tsum r (fun _ _ ↦ raw_nonneg _ _ (location_pos h).le))
  rw [div_le_iff₀ (by positivity),mul_comm,←mul_pow,div_mul_eq_mul_div]
  exact raw_lower h t a b

public lemma amount_pos (h : x ∈ Ioo 0 1) (t : 0 < q) : 0 < amount q x := by
  have := slope_pos h
  have := h.1
  exact lt_of_lt_of_le (by positivity) (lower h t)

public theorem upper (h : x ∈ Ioo 0 1) (t : 0 < q) (a : (16*location x)^L ≤ slope x) :
    amount q x ≤ (L+(1-16*location x)⁻¹)*(q:ℝ)*slope x ^ q := by
  have := slope_pos h
  have := location_pos h
  have y := raw_sum h t
  have z := (hasSum_geometric_of_lt_one (by positivity) (small h)).mul_right (slope x ^ q)
  have b : ∑ r ∈ Finset.range (L*q), raw q r (location x) ≤ (L:ℝ)*q*slope x ^ q := by
    simpa only [Finset.card_range,nsmul_eq_mul,Nat.cast_mul] using
      Finset.sum_le_card_nsmul (Finset.range (L*q)) _ _ (fun r _ ↦ raw_upper h t r)
  have c : ∑' r, raw q (r+L*q) (location x) ≤ (1-16*location x)⁻¹ * slope x ^ q := by
    rw [←z.tsum_eq]
    refine ((summable_nat_add_iff (L*q)).mpr y).tsum_le_tsum (fun r ↦ ?_) z.summable
    refine (raw_coarse h t _).trans ?_
    rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a _) (by positivity)
  rw [amount,←y.sum_add_tsum_nat_add (L*q),add_mul,add_mul]
  have v := sub_pos.mpr (small h)
  exact add_le_add b (c.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast t)) (by positivity)))

end TracePair.Saddle

end
end MandelbrotArea.Periods.RadialSum
