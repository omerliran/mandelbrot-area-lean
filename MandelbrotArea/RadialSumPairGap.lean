module

public import MandelbrotArea.RadialSumPairStatistics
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
# The exponential period factor in each centered pairing moment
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

namespace Means

open Bornology

public theorem count_upper (t : 0 < p) : Arithmetic.count p ≤ 2^(p-1) := by
  rw [← all_count t]
  exact Finset.single_le_sum (f:=Arithmetic.count) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors_self p t.ne')

public lemma proper (h : d ∈ p.properDivisors) : 0 < d ∧ 2*d ≤ p := by
  obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp h
  have t : 0 < d := Nat.pos_of_dvd_of_pos a (by omega)
  obtain ⟨j,rfl⟩ := a
  have l : 2 ≤ j := by
    by_contra! l
    interval_cases j <;> simp at b
  exact ⟨t,by rw [mul_comm]; exact Nat.mul_le_mul_left d l⟩

public theorem proper_bound (p : ℕ) :
    (∑ d ∈ p.properDivisors, Arithmetic.count d) + 1 ≤ 2^(p/2) := by
  have s : (∑ d ∈ p.properDivisors, Arithmetic.count d) ≤
      ∑ i ∈ Finset.range (p/2), 2^i := by
    apply Finset.sum_le_sum_of_injOn (fun d ↦ d-1)
    · intro i a j b e
      have u := (proper a).1
      have v := (proper b).1
      dsimp only at e
      omega
    · refine Finset.image_subset_iff.mpr fun d h ↦ Finset.mem_range.mpr ?_
      obtain ⟨u,v⟩ := proper h
      omega
    · exact fun i a ↦ count_upper (proper a).1
    exact fun _ _ _ ↦ Nat.zero_le _
  have b := geom_sum_mul_add (1:ℕ) (p/2)
  rw [mul_one] at b
  exact (Nat.add_le_add_right s 1).trans_eq b

public theorem count_lower (t : 3 ≤ p) : 2^(p-2)+1 ≤ Arithmetic.count p := by
  have a := all_count (show 0 < p by omega)
  rw [← Nat.cons_self_properDivisors (by omega : p ≠ 0),Finset.sum_cons,
    show p-1 = p-2+1 by omega,pow_succ] at a
  have u : 2^(p/2) ≤ 2^(p-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h := proper_bound p
  omega

public theorem local_gap (t : 3 ≤ p) (u : 0 < k) (j : ℕ) :
    2^(p-2) * (Arithmetic.localData p k (j+2):ℝ) ≤
      ((Arithmetic.count p).factorial:ℝ)^2 * contribution p k ^ (j+2) := by
  have b := count_lower t
  have d : 2 < p*k := lt_of_lt_of_le t (Nat.le_mul_of_pos_right _ u)
  have l := local_bound (by omega : 0 < p) u d (le_trans (Nat.le_add_left 1 _) b) j
  have h : 0 ≤ Arithmetic.localData p k (j+2) := by
    unfold Arithmetic.localData Arithmetic.orbitMoment
    positivity
  have a : 2^(p-2) + 1 ≤ (Arithmetic.count p:ℝ) := by exact_mod_cast b
  exact (mul_le_mul_of_nonneg_right (by linarith) (by exact_mod_cast h)).trans l

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
