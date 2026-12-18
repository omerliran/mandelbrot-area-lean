module

public import MandelbrotArea.RadialSumLogCommonTurns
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
# Closed sums at the individual orders of satellite attachment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

open Polynomial Post.Laurent

@[expose] public def turn (j p q : ℕ) :=
  ∑ w ∈ primitiveRoots q ℂ, change j p w

public lemma all_orders (j p : ℕ) (h : 0 < q) :
    ∑ d ∈ q.divisors, turn j p d = q * average j p q 1 := by
  have d : (↑q.divisors : Set ℕ).PairwiseDisjoint (fun k ↦ primitiveRoots k ℂ) :=
    fun _ _ _ _ b ↦ IsPrimitiveRoot.disjoint b
  rw [average,mul_div_cancel₀ _ (by exact_mod_cast h.ne')]
  unfold turn
  simp only [one_mul]
  rw [← Finset.sum_biUnion d,← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  symm
  refine Finset.sum_bij (fun i _ ↦ rotor q ^ i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    rw [mem_nthRootsFinset h,pow_right_comm,(primitive h).pow_eq_one,one_pow]
  · exact fun _ a _ b e ↦ (primitive h).pow_inj (Finset.mem_range.mp a) (Finset.mem_range.mp b) e
  · have : NeZero q := ⟨h.ne'⟩
    intro w e
    obtain ⟨k,r,v⟩ := (primitive h).eq_pow_of_pow_eq_one ((mem_nthRootsFinset h _).mp e)
    exact ⟨k,Finset.mem_range.mpr r,v⟩

public lemma selected_order (j p : ℕ) (h : 0 < q) :
    turn j p q = ∑ d ∈ q.divisors, mu (q/d) * (d * average j p d 1) := by
  have y := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=turn j p) (g:=fun d ↦ (d:ℂ) * average j p d 1)).mp (fun _ ↦ all_orders j p) q h
  rw [Nat.sum_divisorsAntidiagonal' (fun i l ↦ (ArithmeticFunction.moebius i:ℂ) *
    (l * average j p l 1))] at y
  exact y.symm

@[expose] public def turnValue (j q : ℕ) :=
  ∑ d ∈ q.divisors, mu (q/d) * (d * rotationFormula j d 1)

public theorem turns (j : ℕ) (h : 0 < q) :
    HasSum (fun p ↦ turn j p q) (turnValue j q) := by
  have a (d : ℕ) (t : d ∈ q.divisors) :=
    ((endpoints j (divisor_pos t)).mul_left (d:ℂ)).mul_left (mu (q/d))
  exact (hasSum_sum a).congr_fun fun p ↦ selected_order j p h

@[expose] public def attached (j p q : ℕ) :=
  if 1 < p then ∑ U ∈ Collar.block p, ∑ w ∈ primitiveRoots q ℂ,
    (value j (satellite U w) 1 - value j U 0) else 0

public lemma order_identity (j p : ℕ) (h : 1 < q) : attached j p q = turn j p q := by
  rw [attached,turn]
  split_ifs with b
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w t ↦ ?_
    have y := (mem_primitiveRoots (zero_lt_one.trans h)).mp t
    have a : 1 < orderOf w := by rw [IsPrimitiveRoot.iff_orderOf.mp y]; exact h
    rw [change,ite_eq_left b]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    obtain ⟨_,v⟩ := (attaches U a).contact
    rw [value,value,value,v.root]
  simp only [change,ite_eq_right b,Finset.sum_const_zero]

public theorem contacts (j : ℕ) (h : 1 < q) :
    HasSum (fun p ↦ attached j p q) (turnValue j q) :=
  (turns j (zero_lt_one.trans h)).congr_fun fun p ↦ order_identity j p h

public theorem turn_rational (j q : ℕ) : turnValue j q ∈ Q := by
  apply Q.sum_mem
  intro d _
  have e : mu (q/d) ∈ Q := Q.intCast_mem _
  exact Q.mul_mem e (Q.mul_mem (q_nat d) (rotation_rational j d Q.one_mem))

public theorem reciprocal_contacts (h : 1 < q) :
    HasSum (fun p ↦ attached 0 p q)
      (∑ d ∈ q.divisors, mu (q/d) * (d * (-1 / ((2:ℂ)^d * (2^d-1))))) := by
  have a (d : ℕ) (t : d ∈ q.divisors) :=
    ((reciprocal_average (divisor_pos t)).mul_left (d:ℂ)).mul_left (mu (q/d))
  exact (hasSum_sum a).congr_fun fun p ↦ (order_identity 0 p h).trans
    (selected_order 0 p (zero_lt_one.trans h))

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
