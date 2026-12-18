module

public import MandelbrotArea.RadialSumLogCommonVelocity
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
# Rational all-period sums of incoming chart derivatives at every exact order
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

public theorem primitive_sum (f : ℂ → ℂ) (h : 0 < q) :
    ∑ w ∈ primitiveRoots q ℂ, f w =
      ∑ d ∈ q.divisors, mu (q/d) * ∑ i ∈ Finset.range d, f (rotor d ^ i) := by
  let g := fun n ↦ ∑ w ∈ primitiveRoots n ℂ, f w
  let a := fun n ↦ ∑ i ∈ Finset.range n, f (rotor n ^ i)
  have e (n : ℕ) (v : 0 < n) : ∑ d ∈ n.divisors, g d = a n := by
    have d : (↑n.divisors : Set ℕ).PairwiseDisjoint (fun k ↦ primitiveRoots k ℂ) :=
      fun _ _ _ _ b ↦ IsPrimitiveRoot.disjoint b
    unfold g a
    rw [← Finset.sum_biUnion d,← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    symm
    refine Finset.sum_bij (fun i _ ↦ rotor n ^ i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      rw [mem_nthRootsFinset v,pow_right_comm,(primitive v).pow_eq_one,one_pow]
    · exact fun _ s _ b y ↦ (primitive v).pow_inj (Finset.mem_range.mp s) (Finset.mem_range.mp b) y
    · have : NeZero n := ⟨v.ne'⟩
      intro w b
      obtain ⟨k,r,y⟩ := (primitive v).eq_pow_of_pow_eq_one ((mem_nthRootsFinset v _).mp b)
      exact ⟨k,Finset.mem_range.mpr r,y⟩
  have d := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp e q h
  rw [Nat.sum_divisorsAntidiagonal' (fun i l ↦ (ArithmeticFunction.moebius i:ℂ) * a l)] at d
  exact d.symm

@[expose] public def incoming (j p q : ℕ) :=
  if 1 < p then ∑ U ∈ Collar.block p, ∑ w ∈ primitiveRoots q ℂ,
    ((period (satellite U w):ℂ) * deriv (extended (satellite U w)) 1 *
      (extended (satellite U w) 1)⁻¹^(j+2)) else 0

public lemma contact_rate (j p : ℕ) (h : 1 < q) :
    ∑ w ∈ primitiveRoots q ℂ, velocity j p w = q * (j+1:ℂ) * incoming j p q := by
  unfold incoming
  split_ifs with b
  · simp only [velocity,ite_eq_left b]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun U e ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w t ↦ ?_
    have y := (mem_primitiveRoots (zero_lt_one.trans h)).mp t
    have a : 1 < orderOf w := by rw [IsPrimitiveRoot.iff_orderOf.mp y]; exact h
    obtain ⟨_,v⟩ := (attaches U a).contact
    have d := v.scale
    rw [IsPrimitiveRoot.iff_orderOf.mp y,neg_mul] at d
    rw [v.root,v.periods,IsPrimitiveRoot.iff_orderOf.mp y,Collar.mem_block.mp e,Nat.cast_mul]
    linear_combination -(j+1:ℂ) * p * (extended (satellite U w) 1)⁻¹^(j+2) * d
  simp only [velocity,ite_eq_right b,Finset.sum_const_zero,mul_zero]

@[expose] public def incomingValue (j q : ℕ) :=
  (∑ d ∈ q.divisors, mu (q/d) * (d * speed j d)) / (q * (j+1:ℂ))

public theorem incoming_sum (j : ℕ) (h : 1 < q) :
    HasSum (fun p ↦ incoming j p q) (incomingValue j q) := by
  have a (d : ℕ) (y : d ∈ q.divisors) :=
    ((rates j (divisor_pos y)).mul_left (d:ℂ)).mul_left (mu (q/d))
  refine ((hasSum_sum a).div_const (q * (j+1:ℂ))).congr_fun fun p ↦ ?_
  rw [eq_div_iff (mul_ne_zero (by exact_mod_cast (zero_lt_one.trans h).ne') (Post.Inverted.number j)),
    mul_comm,← contact_rate j p h,primitive_sum _ (zero_lt_one.trans h)]
  refine Finset.sum_congr rfl fun d y ↦ ?_
  rw [rate,mul_div_cancel₀ _ (by exact_mod_cast (divisor_pos y).ne')]

public theorem rational_incoming (j q : ℕ) : incomingValue j q ∈ Q :=
  Q.div_mem (Q.sum_mem fun d t ↦ Q.mul_mem (show mu (q/d) ∈ Q from Q.intCast_mem _)
    (Q.mul_mem (q_nat d) (rational_speed j (divisor_pos t))))
    (Q.mul_mem (q_nat q) (Q.add_mem (q_nat j) Q.one_mem))

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
