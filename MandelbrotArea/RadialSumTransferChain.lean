module

public import MandelbrotArea.RadialSumInnerLimit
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
# A polynomial family of positive path sums extending the finite transfer matrix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

@[expose] public def factors (x : ℂ) (i d : ℕ) :=
  ∏ h ∈ Finset.range d, (x+i+h)

@[expose] public def leg (x : ℂ) (i d : ℕ) := factors x i d / d.factorial

public lemma factors_degree (i d : ℕ) (a : ℂ) :
    Degree d (fun k : ℕ ↦ factors (a-k) i d) := by
  induction d with
  | zero => simpa only [factors,Finset.range_zero,Finset.prod_empty] using Degree.constant 0 1
  | succ d ih =>
    refine (ih.mul (affine_degree (a+i+d) (-1))).congr fun k ↦ ?_
    rw [factors,Finset.prod_range_succ,factors]
    ring

public lemma leg_degree (i d : ℕ) (a : ℂ) :
    Degree d (fun k : ℕ ↦ leg (a-k) i d) := by
  refine ((factors_degree i d a).scale ((d.factorial:ℂ)⁻¹)).congr fun _ ↦ ?_
  rw [leg,div_eq_inv_mul]

public lemma leg_positive (k i d : ℕ) :
    leg (k+1:ℂ) i d = ((k+i+d).choose d:ℂ) := by
  have b : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [leg,div_eq_iff b,mul_comm,←Nat.cast_mul,←Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by push_cast;ring

public lemma leg_negative (h : i+d ≤ p) :
    leg (-(p:ℂ)) i d = (-1:ℂ)^d * ((p-i).choose d:ℂ) := by
  have b : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [leg,div_eq_iff b,mul_assoc,mul_comm _ (d.factorial:ℂ),←Nat.cast_mul,
    ←Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  rw [show (-1:ℂ)^d = ∏ _ ∈ Finset.range d, (-1:ℂ) by simp,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r e ↦ ?_
  rw [Finset.mem_range] at e
  rw [Nat.cast_sub (by omega : r ≤ p-i),Nat.cast_sub (by omega : i ≤ p)]
  ring

@[expose] public def ends (i d : ℕ) :=
  (Finset.range (i+d+1)).filter fun j ↦ 0<j ∧ i ≤ 2*j ∧ 2*j ≤ i+d

public lemma ends_iff : j ∈ ends i d ↔ 0<j ∧ i ≤ 2*j ∧ 2*j ≤ i+d := by
  rw [ends,Finset.mem_filter,Finset.mem_range]
  omega

@[expose] public def chain (x : ℂ) : ℕ → ℕ → ℕ → ℕ → ℂ
  | 0,i,j,d => if i=j ∧ d=0 then 1 else 0
  | n+1,i,j,d =>
    ∑ r ∈ ends i d, leg x i (2*r-i) * chain x n r j (d-(2*r-i))

@[expose] public def closed (x : ℂ) (n m : ℕ) :=
  ∑ i ∈ Finset.Icc 1 m, chain x n i i m

public lemma chain_degree (n i j d : ℕ) (a : ℂ) :
    Degree d (fun k : ℕ ↦ chain (a-k) n i j d) := by
  induction n generalizing i d with
  | zero => simp only [chain]; exact Degree.constant _ _
  | succ n ih =>
    simp only [chain]
    refine Degree.sum _ fun r e ↦ ?_
    have h := ends_iff.mp e
    exact ((leg_degree _ _ a).mul (ih r (d-(2*r-i)))).mono (by omega)

public lemma closed_degree (n m : ℕ) (a : ℂ) :
    Degree m (fun k : ℕ ↦ closed (a-k) n m) :=
  Degree.sum _ (fun _ _ ↦ chain_degree _ _ _ _ _)

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
