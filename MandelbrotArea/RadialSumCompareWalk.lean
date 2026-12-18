module

public import MandelbrotArea.RadialSumEndFinite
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
# An exponential improvement to the first transfer step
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

@[expose] public def tilt (a : ℝ) (n i j d : ℕ) : ℝ :=
  ((d:ℝ)+i-j+n)/(2*a^2) - n/a

public lemma leg (h : 0 < x) (v : i ≤ 2*j) :
    ((1+2*j).choose (2*j-i):ℝ) * (i+1:ℝ) ≤
      ((0+2*j).choose (2*j-i):ℝ) * (j+1:ℝ) * 2 *
       Real.exp (((j:ℝ)+1)/(2*x^2)-1/x) := by
  have y : ((1+2*j).choose (2*j-i):ℝ) * (i+1:ℝ) =
      ((0+2*j).choose (2*j-i):ℝ) * (2*j+1:ℝ) := by
    exact_mod_cast (by simpa using Transfer.recurrence 0 v)
  rw [y,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp _) (by norm_num : (0:ℝ)≤2)) (by positivity))
  field_simp
  nlinarith [sq_nonneg ((j:ℝ)+1-x)]

public lemma walk_bound (h : 0 < x) (n i j d : ℕ) :
    (walk 1 n i j d:ℝ) * (i+1:ℝ) ≤
      (walk 0 n i j d:ℝ) * (j+1:ℝ) * 2^n * Real.exp (tilt x n i j d) := by
  induction n generalizing i d with
  | zero =>
    by_cases b : i=j ∧ d=0
    · rcases b with ⟨rfl,rfl⟩
      simp [walk,tilt]
    simp [walk,b]
  | succ n ih =>
    rw [walk,walk,Nat.cast_sum,Nat.cast_sum]
    simp only [Finset.sum_mul,Nat.cast_mul]
    refine Finset.sum_le_sum fun r e ↦ ?_
    have v := ends_iff.mp e
    have u := mul_le_mul (leg h v.2.1) (ih r (d-(2*r-i))) (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (r+1:ℝ))
    refine le_trans (le_of_eq (by ring)) (u.trans_eq ?_)
    have b : tilt x (n+1) i j d =
        ((r:ℝ)+1)/(2*x^2)-1/x + tilt x n r j (d-(2*r-i)) := by
      rw [tilt,tilt,Nat.cast_add_one,Nat.cast_sub (by omega : 2*r-i ≤ d),Nat.cast_sub v.2.1]
      push_cast
      ring
    rw [b,Real.exp_add,pow_succ]
    ring

@[expose] public def gaussian (m q : ℕ) := Real.exp (-((q:ℝ)^2)/(4*m))

public lemma gaussian_pos (m q : ℕ) : 0 < gaussian m q := Real.exp_pos _

public theorem trace_bound (t : 0 < q) (y : q ≤ m) :
    (Transfer.trace 1 q m:ℝ) ≤ (Transfer.trace 0 q m:ℝ) * 2^q * gaussian m q := by
  have b : (q:ℝ) ≤ m := by exact_mod_cast y
  have c := t.trans_le y
  let a := ((m:ℝ)+q)/q
  have h : 0 < a := by unfold a;positivity
  rw [Transfer.trace,Transfer.trace,Nat.cast_sum,Nat.cast_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have d : Real.exp (tilt a q i i m) ≤ gaussian m q := by
    rw [gaussian,Real.exp_le_exp,tilt,add_sub_cancel_right]
    unfold a
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (i+1:ℝ))
  refine (walk_bound h q i i m).trans ?_
  conv_rhs => rw [mul_right_comm _ (gaussian _ _),mul_right_comm _ ((2:ℝ)^q)]
  exact mul_le_mul_of_nonneg_left d (by positivity)

public theorem scaled (t : 0 < q) (y : q ≤ m) :
    scaledTrace q m 1 ≤ scaledTrace q m 0 * gaussian m q := by
  rw [scaledTrace,scaledTrace,pow_one,pow_zero,mul_one,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (trace_bound t y)
    (by positivity : 0 ≤ (m:ℝ))) (by positivity : 0 ≤ (q:ℝ))).trans_eq ?_
  ring

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
