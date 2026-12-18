module

public import MandelbrotArea.RadialSumForwardShort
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
# A restricted Möbius sum for the inverse coefficient pairs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open LogMean Rotation ArithmeticFunction

public lemma multiplicative (h : Nat.Coprime m d) : mu (m*d) = mu m * mu d := by
  rw [mu,mu,mu,isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]

public lemma mu_square (h : Squarefree n) : mu n^2 = 1 := by
  rw [mu,← Int.cast_pow,moebius_sq_eq_one_of_squarefree h,Int.cast_one]

public lemma filtered_divisors (h : Squarefree m) (v : 0 < n) (d : m ∣ n) (u : 0 < k) :
    n.divisors.filter (fun i ↦ i ∣ m ∧ Nat.Coprime i k) = (m / m.gcd k).divisors := by
  have y := Nat.gcd_dvd_left m k
  have a := Nat.pos_of_ne_zero h.ne_zero
  have l := Nat.div_pos (Nat.le_of_dvd a y) (Nat.gcd_pos_of_pos_left k a)
  ext i
  rw [Finset.mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨_,b,c⟩
    exact ⟨(c.of_dvd_right (Nat.gcd_dvd_right m k)).dvd_of_dvd_mul_left
      (by rwa [Nat.mul_div_cancel' y]),l.ne'⟩
  rintro ⟨b,_⟩
  have w := b.trans (Nat.div_dvd_of_dvd y)
  exact ⟨⟨w.trans d,v.ne'⟩,w,(Nat.coprime_div_gcd_of_squarefree h u.ne').of_dvd_left b⟩

public theorem filtered_sum (h : Squarefree m) (v : 0 < n) (d : m ∣ n) (u : 0 < k) :
    (∑ i ∈ n.divisors, if i ∣ m ∧ Nat.Coprime i k then mu i else 0) =
      if m ∣ k then 1 else 0 := by
  rw [← Finset.sum_filter,filtered_divisors h v d u,mu_divisors]
  have e : m / m.gcd k = 1 ↔ m ∣ k := by
    constructor
    · intro a
      have b := Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)
      rw [a,mul_one] at b
      exact b ▸ Nat.gcd_dvd_right m k
    intro a
    rw [Nat.gcd_eq_left a,Nat.div_self (Nat.pos_of_ne_zero h.ne_zero)]
  simp only [e]

public lemma product (v : Nat.Coprime d p) (b : m ∣ p) (l : k ∣ p) :
    mu d * mu (p/m) * mu (p/k) =
      mu (d*p/m) * mu (d*p/k) * mu d := by
  rw [Nat.mul_div_assoc _ b,Nat.mul_div_assoc _ l,
    multiplicative (v.of_dvd_right (Nat.div_dvd_of_dvd b)),
    multiplicative (v.of_dvd_right (Nat.div_dvd_of_dvd l))]
  by_cases z : mu d = 0
  · simp [z]
  linear_combination -(mu (p/m) * mu (p/k) * mu d) * mu_square (mu_support z)

public lemma unitary_or_zero (w : k ∣ p) (h : Nat.Coprime d k)
    (l : ¬ Nat.Coprime d p) : mu (d*p/k) = 0 := by
  rw [Nat.mul_div_assoc _ w]
  by_contra e
  apply l
  have b := Nat.coprime_of_squarefree_mul (mu_support e)
  exact (Nat.mul_div_cancel' w) ▸ Nat.coprime_mul_iff_right.mpr ⟨h,b⟩

@[expose] public def pairWeight (p d m k : ℕ) :=
  if m ∣ p ∧ k ∣ p then unitary p d * mu (p/m) * mu (p/k) else 0

public theorem pair_weight (t : 0 < d) (h : m ∣ d*p) (b : k ∣ d*p) :
    pairWeight p d m k = mu (d*p/m) * mu (d*p/k) *
      (if d ∣ d*p/m ∧ Nat.Coprime d k then mu d else 0) := by
  have u : d ∣ d*p/m ↔ m ∣ p := by
    rw [Nat.dvd_div_iff_mul_dvd h,mul_comm m,Nat.mul_dvd_mul_iff_left t]
  simp only [pairWeight,u]
  by_cases e : m ∣ p ∧ Nat.Coprime d k
  · have y := e.2.symm.dvd_of_dvd_mul_left b
    rw [ite_eq_left e,ite_eq_left (And.intro e.1 y),Rotation.unitary]
    split
    · exact product (by assumption) e.1 y
    next l => rw [unitary_or_zero y e.2 l]; ring
  rw [ite_eq_right e,mul_zero]
  split
  next l =>
    rw [Rotation.unitary,ite_eq_right (fun g ↦ e ⟨l.1,g.of_dvd_right l.2⟩)]
    ring
  rfl

public theorem pair_sum (h : m ∈ n.divisors) (b : k ∈ n.divisors) :
    (∑ p ∈ n.divisors, pairWeight p (n/p) m k) =
      if n ∣ m*k then mu (n/m) * mu (n/k) else 0 := by
  have a := Nat.dvd_of_mem_divisors h
  have s := Nat.dvd_of_mem_divisors b
  have t := Nat.pos_of_ne_zero (Nat.mem_divisors.mp b).2
  rw [← Nat.sum_divisorsAntidiagonal (fun p d ↦ pairWeight p d m k),
    Nat.sum_divisorsAntidiagonal' (fun p d ↦ pairWeight p d m k)]
  have v (d : ℕ) (e : d ∈ n.divisors) :
      pairWeight (n/d) d m k = mu (n/m) * mu (n/k) *
        (if d ∣ n/m ∧ Nat.Coprime d k then mu d else 0) := by
    have r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e)
    have l := pair_weight (p:=n/d) (m:=m) (k:=k) (divisor_pos e)
      (by rwa [r]) (by rwa [r])
    rwa [r] at l
  rw [Finset.sum_congr rfl v,←Finset.mul_sum]
  by_cases x : mu (n/m) = 0
  · simp [x]
  rw [filtered_sum (mu_support x) t (Nat.div_dvd_of_dvd a) (divisor_pos b)]
  simp only [Nat.div_dvd_iff_dvd_mul a (divisor_pos h),mul_ite,mul_one,mul_zero]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
