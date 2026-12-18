module

public import MandelbrotArea.RadialSumRotationToggle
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
# Finite period support for every paired reciprocal order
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

public lemma admissible (u : 0 < k) (h : combined j n k ≠ 0) :
    ∃ r b : ℕ, n = r*b ∧ 0 < r ∧ r ≤ j+1 ∧ Squarefree b := by
  obtain ⟨p,d,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have a := Nat.dvd_of_mem_divisors d
  have t := Nat.pos_of_ne_zero (Nat.mem_divisors.mp d).2
  have v := Nat.div_pos (Nat.le_of_dvd t a) (divisor_pos d)
  rw [coupled] at e
  obtain ⟨r,b,y,l⟩ := active_factor (divisor_pos d) (Nat.mul_pos v u)
    (right_ne_zero_of_mul (left_ne_zero_of_mul e)) (left_ne_zero_of_mul (left_ne_zero_of_mul e))
  rw [Nat.mul_div_cancel' a] at y
  exact ⟨r,b,y,l⟩

public theorem small_primes (u : 0 < k) (h : combined j n k ≠ 0)
    (t : q.Prime) (d : q ∣ n) : q ≤ j+1 := by
  by_contra! v
  obtain ⟨r,b,y,l,a,s⟩ := admissible u h
  have c := t.coprime_iff_not_dvd.mpr (show ¬q ∣ r from
    fun i ↦ v.not_ge ((Nat.le_of_dvd l i).trans a))
  obtain ⟨m,rfl⟩ := d
  have z : 0 < b := Nat.pos_of_ne_zero s.ne_zero
  have g : 0 < m := Nat.pos_of_mul_pos_left (show 0 < q*m by rw [y]; exact Nat.mul_pos l z)
  have e : ¬q ∣ m := by
    intro i
    have w : q*q ∣ r*b := y ▸ Nat.mul_dvd_mul_left q i
    apply Nat.squarefree_iff_prime_squarefree.mp s q t
    exact (Nat.coprime_mul_iff_left.mpr ⟨c,c⟩).dvd_of_dvd_mul_left w
  exact h (cancel t v e g u)

@[expose] public def cutoff (j : ℕ) := (j+1)*(j+1).factorial

public theorem finite (u : 0 < k) (h : cutoff j < n) : combined j n k = 0 := by
  by_contra v
  obtain ⟨r,b,e,t,l,s⟩ := admissible u v
  have y : b ∣ (j+1).factorial := by
    rw [← Nat.prod_primeFactors_of_squarefree s,Nat.prod_primeFactors_dvd_iff
      (Nat.factorial_pos _).ne']
    intro q a
    obtain ⟨m,d,_⟩ := Nat.mem_primeFactors.mp a
    have f : q ∣ n := by rw [e]; exact d.trans (dvd_mul_left _ _)
    exact Nat.mem_primeFactors.mpr
      ⟨m,Nat.dvd_factorial m.pos (small_primes u v m f),(Nat.factorial_pos _).ne'⟩
  exact h.not_ge (e.trans_le (Nat.mul_le_mul l (Nat.le_of_dvd (Nat.factorial_pos _) y)))

public theorem first_combined (u : 0 < k) :
    combined 0 n k = if n = 1 then (1/4:ℂ)^k else 0 := by
  rcases lt_trichotomy n 1 with h|rfl|h
  · simp [combined,show n = 0 by omega]
  · simp [combined,coupled,unitary,LogMean.mu,main_row,fixedTerm,map_ofNat]
    rw [← mul_inv,← mul_pow]
    norm_num
  rw [ite_eq_right h.ne',finite u (by simpa [cutoff] using h)]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
