module

public import MandelbrotArea.RadialSumRotationFactor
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
# Cancellation of a large prime from a paired moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open Finset

public lemma split_prime (t : q.Prime) (l : ¬q ∣ n) (u : 0 < n) :
    (q*n).divisors = n.divisors ∪ n.divisors.image (q * ·) ∧
      Disjoint n.divisors (n.divisors.image (q * ·)) := by
  have a := t.pos
  have z : q*n ≠ 0 := (Nat.mul_pos a u).ne'
  constructor
  · ext x
    rw [Finset.mem_union,Finset.mem_image,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · intro e
      by_cases k : q ∣ x
      · obtain ⟨i,rfl⟩ := k
        exact Or.inr ⟨i,Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left a).mp e.1,u.ne'⟩,rfl⟩
      exact Or.inl ⟨(t.coprime_iff_not_dvd.mpr k).symm.dvd_of_dvd_mul_left e.1,u.ne'⟩
    · rintro (e | ⟨x,d,rfl⟩)
      · exact ⟨dvd_trans e.1 (Nat.dvd_mul_left _ _),z⟩
      exact ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp d).1,z⟩
  apply Finset.disjoint_left.mpr
  intro x e d
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp d
  exact l (dvd_trans (Nat.dvd_mul_right _ _) (Nat.mem_divisors.mp e).1)

public lemma sign (t : q.Prime) (l : ¬q ∣ p*d) :
    unitary p (q*d) = -unitary (q*p) d := by
  have b : ¬q ∣ p := fun e ↦ l (e.trans (dvd_mul_right _ _))
  have e : ¬q ∣ d := fun e ↦ l (e.trans (dvd_mul_left _ _))
  by_cases a : Nat.Coprime d p
  · rw [unitary,unitary,ite_eq_left (Nat.coprime_mul_iff_left.mpr
      ⟨t.coprime_iff_not_dvd.mpr b,a⟩),ite_eq_left (Nat.coprime_mul_iff_right.mpr
      ⟨(t.coprime_iff_not_dvd.mpr e).symm,a⟩),mu_prime t e]
  rw [unitary,unitary,ite_eq_right (fun y ↦ a (Nat.coprime_mul_iff_left.mp y).2),
    ite_eq_right (fun y ↦ a (Nat.coprime_mul_iff_right.mp y).2),neg_zero]

@[expose] public def coupled (j k p d : ℕ) :=
  unitary p d * row j p (d*k) * conj (row j p (d*k))

@[expose] public def combined (j n k : ℕ) :=
  ∑ p ∈ n.divisors, coupled j k p (n/p)

public theorem cancel (t : q.Prime) (h : j+1 < q) (l : ¬q ∣ n)
    (u : 0 < n) (v : 0 < k) : combined j (q*n) k = 0 := by
  obtain ⟨e,b⟩ := split_prime t l u
  rw [combined,e,sum_union b,sum_image (fun _ _ _ _ y ↦ Nat.mul_left_cancel t.pos y),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p a ↦ ?_
  have d := Nat.dvd_of_mem_divisors a
  have r : ¬q ∣ p := fun i ↦ l (i.trans d)
  have x := Nat.div_pos (Nat.le_of_dvd u d) (divisor_pos a)
  have y : ¬q ∣ p*(n/p) := by rwa [Nat.mul_div_cancel' d]
  rw [coupled,coupled,Nat.mul_div_assoc _ d,Nat.mul_div_mul_left _ _ t.pos,sign t y,
    row_toggle t h r (divisor_pos a) (Nat.mul_pos x v),mul_assoc q (n/p) k,map_neg]
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
