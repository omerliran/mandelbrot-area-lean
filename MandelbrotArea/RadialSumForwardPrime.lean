module

public import MandelbrotArea.RadialSumForwardSharp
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
# The active pairs for the first interval of inverse powers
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

open LogMean Rotation
variable {r s : ℕ}

@[expose] public def link (j n k r s : ℕ) :=
  if n ∣ r*s then channel j n k r * conj (channel j n k s) else 0

public lemma single_prime (t : q.Prime) (b : r ∣ q*d) (u : 0 < r) (h : r < 2*q) (e : d ∣ r) :
    r = d ∨ r = q := by
  have l : 0 < d := Nat.pos_of_dvd_of_pos e u
  obtain ⟨a,rfl⟩ := e
  have v : a ∣ q := (Nat.mul_dvd_mul_iff_left l).mp (by rwa [mul_comm q] at b)
  rcases (Nat.dvd_prime t).mp v with rfl|rfl
  · exact Or.inl (mul_one _)
  right
  have y := Nat.lt_of_mul_lt_mul_right h
  rw [show d = 1 by omega,one_mul]

public lemma prime_multiple (u : 0 < r) (h : r < 2*q) (e : q ∣ r) : r = q := by
  obtain ⟨a,rfl⟩ := e
  rw [mul_comm] at h
  have y := Nat.lt_of_mul_lt_mul_right h
  have v : a ≠ 0 := by intro b; simp [b] at u
  rw [show a=1 by omega,mul_one]

public theorem prime_link (t : q.Prime) (h : j+1 < 2*q) (u : 0 < k)
    (l : r ∈ (q*d).divisors) (m : s ∈ (q*d).divisors)
    (y : link j (q*d) k r s ≠ 0) :
    (r=q ∧ (s=d ∨ s=q)) ∨ (s=q ∧ (r=d ∨ r=q)) := by
  rw [link] at y
  split at y
  next e =>
    have b : r ≤ j+1 := by
      by_contra! x
      exact y (by rw [inactive l u x,zero_mul])
    have v : s ≤ j+1 := by
      by_contra! x
      exact y (by rw [inactive m u x,map_zero,mul_zero])
    rcases t.dvd_mul.mp ((dvd_mul_right q d).trans e) with a|a
    · have i := prime_multiple (divisor_pos l) (b.trans_lt h) a
      rw [i] at e
      exact Or.inl ⟨i,single_prime t (Nat.dvd_of_mem_divisors m) (divisor_pos m)
        (v.trans_lt h) ((Nat.mul_dvd_mul_iff_left t.pos).mp e)⟩
    have i := prime_multiple (divisor_pos m) (v.trans_lt h) a
    rw [i,mul_comm r] at e
    exact Or.inr ⟨i,single_prime t (Nat.dvd_of_mem_divisors l) (divisor_pos l)
      (b.trans_lt h) ((Nat.mul_dvd_mul_iff_left t.pos).mp e)⟩
  contradiction

public theorem doublet (t : q.Prime) (h : j+1 < 2*q) (u : 0 < k)
    (e : 0 < d) :
    combined j (q*d) k = ∑ r ∈ ({q,d} : Finset ℕ), ∑ s ∈ ({q,d} : Finset ℕ),
      link j (q*d) k r s := by
  have a := (Nat.mul_pos t.pos e).ne'
  have l : ({q,d} : Finset ℕ) ⊆ (q*d).divisors := Finset.insert_subset
    (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,a⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,a⟩))
  rw [autocorrelation]
  change (∑ r ∈ (q*d).divisors, ∑ s ∈ (q*d).divisors, link j (q*d) k r s) = _
  rw [← Finset.sum_subset l]
  · refine Finset.sum_congr rfl fun r x ↦ (Finset.sum_subset l ?_).symm
    intro s b y
    by_contra v
    have f := prime_link t h u (l x) b v
    simp at y
    tauto
  intro r x y
  refine Finset.sum_eq_zero fun s b ↦ ?_
  by_contra v
  have f := prime_link t h u x b v
  simp at y
  tauto

public theorem off_diagonal (t : q.Prime) (h : j+1 < 2*q) (u : 0 < k)
    (e : 0 < d) (b : d ≠ q) :
    combined j (q*d) k = link j (q*d) k q q + link j (q*d) k q d + link j (q*d) k d q := by
  have v : link j (q*d) k d d = 0 := by
    have l : d ∈ (q*d).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_left _ _,(Nat.mul_pos t.pos e).ne'⟩
    by_contra x
    have y := prime_link t h u l l x
    tauto
  rw [doublet t h u e]
  simp [Finset.sum_insert (by simpa using b.symm : q ∉ ({d} : Finset ℕ)),v]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
