module

public import MandelbrotArea.RadialSumBandRange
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
# Nonnegativity and a uniform bound for all short inverse traces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Band

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def value (q r k : ℕ) :=
  (↑(q+r):ℝ) * (Transfer.trace k q (q+r):ℝ) / ((q:ℝ) * (2^q)^k)

public lemma value_nonneg (q r k : ℕ) : 0 ≤ value q r k := by
  unfold value
  positivity

public lemma value_zero (t : Window q r) : value q r 0 = main q r := by
  have e : (q:ℝ) ≠ 0 := by exact_mod_cast t.pos.ne'
  have y := trace_base t.pos (Nat.le_add_right q r) t.growth t.less
  rw [value,←Nat.cast_mul,y,main,D,pow_zero,mul_one]
  push_cast
  field_simp

public lemma value_one (t : Window q r) : value q r 1 ≤ loss q r := by
  have e : 0 < (q:ℝ) := by exact_mod_cast t.pos
  have y := trace_bound t.pos (Nat.le_add_right q r) t.growth t.less 1
  rw [one_mul,Nat.add_sub_cancel_left,show (1:ℕ)+2=3 by decide] at y
  rw [value,div_le_iff₀ (by positivity),← Nat.cast_mul]
  refine (Nat.cast_le.mpr y).trans_eq ?_
  rw [loss,D,div_pow,pow_one]
  push_cast
  field_simp

public lemma factor_step (t : Window q r) (k : ℕ) :
    (↑(k+3):ℝ)^q * 2^(q+r) ≤ (↑(k+2):ℝ)^q * 2^q * 2^q := by
  have y : (↑(k+3):ℝ)*(4/3) ≤ (↑(k+2):ℝ)*2 := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [pow_add,mul_comm ((2:ℝ)^q) (2^r),←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.geometric (by positivity :
    0 ≤ (↑(k+3):ℝ)^q)) (by positivity : 0 ≤ (2:ℝ)^q)).trans ?_
  rw [←mul_pow,←mul_pow (↑(k+2):ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) y _) (by positivity)

public theorem next (t : Window q r) (k : ℕ) : value q r (k+1) ≤ value q r k := by
  have e : 0 < (q:ℝ) := by exact_mod_cast t.pos
  let R := fun k ↦ (Transfer.trace k q (q+r):ℝ)
  have h : R (k+1) * (↑(k+2):ℝ)^q * 2^q ≤ R k * (↑(k+3):ℝ)^q * 2^(q+r) := by
    unfold R
    exact_mod_cast trace_le k q (q+r)
  have y : R (k+1) ≤ R k * 2^q := by
    apply le_of_mul_le_mul_right _ (show 0 < (↑(k+2):ℝ)^q * 2^q by positivity)
    rw [←mul_assoc]
    refine h.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (factor_step t k) (Nat.cast_nonneg _)).trans_eq ?_
    unfold R
    ring
  rw [value,value,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _))
    (by positivity)).trans_eq ?_
  rw [pow_succ]
  unfold R
  ring

public theorem high (t : Window q r) (e : 0 < k) : value q r k ≤ loss q r :=
  (antitone_nat_of_succ_le (next t) e).trans (value_one t)

public theorem short_next (t : Window q r) (k : ℕ) :
    Rotation.short (q+r-1) q (q*(k+1)) =
      (((value q r k - value q r (k+1)) / (↑(k+1):ℝ):ℝ):ℂ) := by
  obtain ⟨N⟩ := has_motion t.pos
  have b := short_formula N (Nat.add_pos_left t.pos r) t.growth (Nat.succ_pos k)
  rw [Nat.cast_add_one,Transfer.trace_eq,← Nat.cast_add_one (R:=ℂ) k,
    Transfer.trace_eq] at b
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.pos.ne'
  rw [b,value,value,pow_mul,pow_succ]
  push_cast
  rw [pow_succ ((2:ℂ)^q) k]
  have u : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

public theorem main_short (t : Window q r) :
    Rotation.short (q+r-1) q q = ((main q r - value q r 1:ℝ):ℂ) := by
  simpa only [zero_add,mul_one,Nat.cast_one,div_one,value_zero t] using short_next t 0

public theorem high_bound (t : Window q r) (e : 1 < k) :
    ‖Rotation.short (q+r-1) q (q*k)‖ ≤ loss q r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [short_next t,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr (next t k)) (Nat.cast_nonneg _))]
  exact (div_le_self (sub_nonneg.mpr (next t k)) (by exact_mod_cast e.le)).trans
    ((sub_le_self _ (value_nonneg _ _ _)).trans (high t (by omega)))

public theorem first_bounds (t : Window q r) :
    0 ≤ main q r - value q r 1 ∧ main q r - value q r 1 ≤ main q r :=
  ⟨sub_nonneg.mpr ((value_one t).trans (loss_main t)),sub_le_self _ (value_nonneg _ _ _)⟩

end TracePair.Band

end
end MandelbrotArea.Periods.RadialSum
