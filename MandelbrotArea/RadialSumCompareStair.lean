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
# Gaussian decay in the lower binomial staircase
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

public lemma stair_next (h : 0 < m) (e : i ≤ m) :
    stair m (i+1) * (2*m-i:ℝ) = stair m i * (2*m-2*i:ℝ) := by
  have a := Nat.choose_mul_succ_eq (2*m-(i+1)) m
  rw [show 2*m-(i+1)+1=2*m-i by omega,show 2*m-i-m=m-i by omega] at a
  have b : ((2*m-(i+1)).choose m:ℝ)*(2*m-i:ℝ) =
      ((2*m-i).choose m:ℝ)*((m:ℝ)-i) := by
    have g := congrArg (fun n : ℕ ↦ (n:ℝ)) a
    simpa only [Nat.cast_mul,Nat.cast_sub e,Nat.cast_sub (by omega : i ≤ 2*m),Nat.cast_ofNat] using g
  rw [stair,stair,pow_succ]
  linear_combination 2^((i:ℕ)+1) * b

public lemma stair_factor (h : 0 < m) (e : i ≤ m) :
    stair m (i+1) ≤ stair m i * Real.exp (-(i:ℝ)/(2*m)) := by
  have a : (i:ℝ) ≤ m := by exact_mod_cast e
  have y : 0 < (m:ℝ) := by exact_mod_cast h
  have d : 0 < (2*m-i:ℝ) := by linarith
  apply le_of_mul_le_mul_right _ d
  rw [stair_next h e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (stair_nonneg _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) d.le)
  field_simp
  nlinarith [sq_nonneg (i:ℝ)]

public lemma stair_gaussian (h : 0 < m) (e : i ≤ m) :
    stair m i ≤ stair m 0 * Real.exp (-((i:ℝ)*(i-1))/(4*m)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have u : i ≤ m := by omega
    refine (stair_factor h u).trans ((mul_le_mul_of_nonneg_right (ih u)
      (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc,←Real.exp_add,Nat.cast_add_one]
    congr 2
    ring

public lemma stair_drop (h : 0 < q) (y : q ≤ m) :
    stair m (q+q) ≤ stair m q * gaussian m q := by
  have b (k : ℕ) : stair m (q+k) ≤ stair m q * Real.exp (-((q:ℝ)*k)/(2*m)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases le_or_gt (q+k) m with e|e
      · rw [←Nat.add_assoc]
        refine (stair_factor (h.trans_le y) e).trans
          ((mul_le_mul ih (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (neg_le_neg (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k] :
              (q:ℝ) ≤ ↑(q+k))) (by positivity))) (Real.exp_pos _).le
            (mul_nonneg (stair_nonneg _ _) (Real.exp_pos _).le)).trans_eq ?_)
        rw [mul_assoc,←Real.exp_add,Nat.cast_add_one]
        congr 2
        ring
      rw [stair_zero (h.trans_le y) (by omega : m < q+k.succ)]
      exact mul_nonneg (stair_nonneg _ _) (Real.exp_pos _).le
  refine (b q).trans (mul_le_mul_of_nonneg_left ?_ (stair_nonneg _ _))
  have := h.trans_le y
  rw [gaussian,Real.exp_le_exp]
  field_simp
  linarith

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
