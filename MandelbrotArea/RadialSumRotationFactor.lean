module

public import MandelbrotArea.RadialSumRotationCoefficients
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
# Large primes can occur only once in an active row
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

open ArithmeticFunction

public lemma mu_support (h : LogMean.mu n ≠ 0) : Squarefree n :=
  moebius_ne_zero_iff_squarefree.mp fun b ↦ h (by rw [LogMean.mu,b,Int.cast_zero])

public lemma mu_prime (t : q.Prime) (h : ¬q ∣ n) : LogMean.mu (q*n) = -LogMean.mu n := by
  rw [LogMean.mu,LogMean.mu,isMultiplicative_moebius.map_mul_of_coprime
    (t.coprime_iff_not_dvd.mpr h),moebius_apply_prime t]
  push_cast
  ring

public theorem row_support (t : 0 < p) (u : 0 < k) (e : row j p k ≠ 0) :
    ∃ r b : ℕ, p = r*b ∧ 0 < r ∧ r ≤ j+1 ∧ Squarefree b := by
  have y := split_row j t (dvd_mul_right p k)
  rw [Nat.mul_div_cancel_left _ t] at y
  rw [y] at e
  obtain ⟨r,d,a⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  have b := Nat.dvd_of_mem_divisors d
  have l : r ≤ j+1 := by
    by_contra! v
    rw [short_zero (b.trans (dvd_mul_right _ _)) (Nat.mul_pos t u) v,mul_zero] at a
    contradiction
  exact ⟨r,p/r,(Nat.mul_div_cancel' b).symm,divisor_pos d,l,
    mu_support (left_ne_zero_of_mul a)⟩

public theorem active_factor (t : 0 < p) (u : 0 < k) (e : row j p k ≠ 0)
    (h : unitary p d ≠ 0) :
    ∃ r b : ℕ, p*d = r*b ∧ 0 < r ∧ r ≤ j+1 ∧ Squarefree b := by
  obtain ⟨r,b,rfl,l,s,v⟩ := row_support t u e
  rw [unitary] at h
  split_ifs at h with a
  · exact ⟨r,b*d,mul_assoc _ _ _,l,s,(Nat.squarefree_mul
      (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) a.symm)).mpr ⟨v,mu_support h⟩⟩
  contradiction

public theorem row_toggle (t : q.Prime) (h : j+1 < q) (l : ¬q ∣ p)
    (u : 0 < p) (v : 0 < k) : row j (q*p) k = -row j p (q*k) := by
  have y := split_row j (Nat.mul_pos t.pos u) (dvd_mul_right (q*p) k)
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos t.pos u)] at y
  have a := split_row j u (dvd_mul_right p (q*k))
  rw [Nat.mul_div_cancel_left _ u,← mul_left_comm q p k,← mul_assoc] at a
  rw [y,a,← Finset.sum_neg_distrib]
  have s : p.divisors ⊆ (q*p).divisors := fun r e ↦ Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors e).trans (dvd_mul_left _ _),(Nat.mul_pos t.pos u).ne'⟩
  rw [← Finset.sum_subset s]
  · refine Finset.sum_congr rfl fun r e ↦ ?_
    have d := Nat.dvd_of_mem_divisors e
    rw [Nat.mul_div_assoc _ d,mu_prime t (fun b ↦ l (b.trans (Nat.div_dvd_of_dvd d))),neg_mul]
  intro r e w
  have d := Nat.dvd_of_mem_divisors e
  have z : q ∣ r := by
    by_contra i
    exact w (Nat.mem_divisors.mpr
      ⟨(t.coprime_iff_not_dvd.mpr i).symm.dvd_of_dvd_mul_left d,u.ne'⟩)
  rw [short_zero (d.trans (dvd_mul_right _ _)) (Nat.mul_pos (Nat.mul_pos t.pos u) v)
    (h.trans_le (Nat.le_of_dvd (divisor_pos e) z)),mul_zero]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
