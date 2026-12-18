module

public import MandelbrotArea.RadialSumPairJet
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
# An elimination recursion for distinct power traces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Arithmetic

open Polynomial

open scoped Classical
variable {I : Type}

@[expose] public def merge (h : Fin (n+1) → ℕ) (i t : Fin n) :=
  (if i = t then h 0 else 0) + h t.succ

/-- The inputs are the ordinary power traces including order zero. -/
@[expose] public def distinct (r : ℕ → ℚ) : ∀ n : ℕ, (Fin n → ℕ) → ℚ
  | 0, _ => 1
  | n+1, h => r (h 0) * distinct r n (fun i ↦ h i.succ) -
      ∑ i : Fin n, distinct r n (merge h i)

@[expose] public def product (v : I → ℂ) (h : Fin n → ℕ) (e : Fin n ↪ I) :=
  ∏ i, v (e i) ^ h i

public theorem merge_product (v : I → ℂ) (h : Fin (n+1) → ℕ)
    (e : Fin n ↪ I) (i : Fin n) :
    product v (merge h i) e = v (e i) ^ h 0 * product v (fun l ↦ h l.succ) e := by
  unfold product merge
  simp only [pow_add,Finset.prod_mul_distrib]
  congr 1
  convert Fintype.prod_ite_eq i (fun t ↦ v (e t) ^ h 0) using 1
  exact Finset.prod_congr rfl fun t _ ↦ by split_ifs <;> simp

variable [Fintype I]

public theorem unselected (v : I → ℂ) (e : Fin n ↪ I) :
    (∑ u : {x // x ∉ Set.range e}, v u.val) = ∑ i, v i - ∑ i, v (e i) := by
  let _ : Fintype (Set.range e) := Subtype.fintype (fun x ↦ x ∈ Set.range e)
  have a := Equiv.sum_comp (Equiv.ofInjective e e.injective)
    (fun u : Set.range e ↦ v u.val)
  change (∑ i, v (e i)) = _ at a
  rw [a,eq_sub_iff_add_eq,add_comm]
  exact Fintype.sum_subtype_add_sum_subtype (fun x ↦ x ∈ Set.range e) v

public theorem peel (v : I → ℂ) (h : Fin (n+1) → ℕ) :
    (∑ e : Fin (n+1) ↪ I, product v h e) =
      ∑ e : Fin n ↪ I, ((∑ i, v i ^ h 0) - ∑ i, v (e i) ^ h 0) *
        product v (fun l ↦ h l.succ) e := by
  rw [← Equiv.sum_comp (Equiv.embeddingFinSucc n I).symm (product v h),Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← unselected (fun i ↦ v i ^ h 0) e,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold product
  rw [Fin.prod_univ_succ]
  simp only [Equiv.coe_embeddingFinSucc_symm,Fin.cons_zero,Fin.cons_succ]

public theorem eliminate {r : ℕ → ℚ} (v : I → ℂ) (a : ∀ k, (r k : ℂ) = ∑ i, v i ^ k)
    (n : ℕ) (h : Fin n → ℕ) :
    (distinct r n h : ℂ) = ∑ e : Fin n ↪ I, product v h e := by
  induction n with
  | zero => simp [distinct,product]
  | succ n ih =>
    rw [distinct,peel]
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_sum,a,ih,merge_product]
    rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [sub_mul,Finset.sum_mul]

end Arithmetic

end TracePair

end
end MandelbrotArea.Periods.RadialSum
