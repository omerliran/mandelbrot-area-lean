module

public import MandelbrotArea.RadialSumCompareWalk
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
# A fixed surplus in the upper binomial staircase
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

@[expose] public def rise (m i : ℕ) := ((2*m+i).choose m:ℝ) / 2^i

public lemma rise_nonneg (m i : ℕ) : 0 ≤ rise m i := by unfold rise;positivity

public lemma rise_zero (m : ℕ) : rise m 0 = stair m 0 := by simp [rise,stair]

public lemma rise_next (m i : ℕ) :
    rise m i * (2*m+(i+1):ℝ) = rise m (i+1) * (2*m+2*(i+1):ℝ) := by
  have a := Nat.choose_mul_succ_eq (2*m+i) m
  rw [show 2*m+i+1-m=m+(i+1) by omega,show 2*m+i+1=2*m+(i+1) by omega] at a
  have b : ((2*m+i).choose m:ℝ)*(2*m+(i+1):ℝ) =
      ((2*m+(i+1)).choose m:ℝ)*((m:ℝ)+(i+1)) := by exact_mod_cast a
  rw [rise,rise,pow_succ]
  field_simp
  linear_combination b

public lemma rise_factor (e : i+1 ≤ m) :
    rise m i ≤ rise m (i+1)*Real.exp (((i:ℝ)+1)/(2*m)-((i:ℝ)+1)^2/(6*m^2)) := by
  have h : 0 < m := by omega
  have b : (i:ℝ)+1 ≤ m := by exact_mod_cast e
  have y : 0 < 2*(m:ℝ)+(i+1) := by positivity
  apply le_of_mul_le_mul_right _ y
  rw [rise_next,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rise_nonneg _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) y.le)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg ((i:ℝ)+1))]

@[expose] public def premium (m q : ℕ) := (q:ℝ)*(q+1)/(4*m) - (q:ℝ)^3/(18*m^2)

public theorem rise_gaussian (h : 0 < m) (e : i ≤ m) :
    stair m 0 ≤ rise m i * Real.exp (premium m i) := by
  induction i with
  | zero => simp [premium,rise_zero]
  | succ i ih =>
    refine (ih (by omega)).trans ((mul_le_mul_of_nonneg_right (rise_factor e)
      (Real.exp_pos _).le).trans ?_)
    rw [mul_assoc,←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (rise_nonneg _ _)
    rw [premium,premium,Nat.cast_add_one]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) i]

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
