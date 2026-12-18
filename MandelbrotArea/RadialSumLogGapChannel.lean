module

public import MandelbrotArea.RadialSumLogGapBulb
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
# Explicit row means for every fixed integral pole order at zero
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

namespace Gap

open Polynomial

public lemma channel_eq (d : p ∣ n+1) (t : 0 < p) (b : U ∈ Collar.block p) (F : ℂ → ℂ) :
    kernel n (central U) F = (n+1:ℂ) * Test.channel F (n+1) U := by
  have e := Collar.mem_block.mp b
  have s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) d) t
  have u : (((n+1)/p:ℕ):ℂ) ≠ 0 := by exact_mod_cast s.ne'
  rw [kernel,Tip.length_eq,e,Test.channel,Test.entry,e,← Nat.cast_succ ((n+1)/p-1),
    Nat.succ_eq_add_one,Nat.sub_add_cancel s]
  have y : (n+1:ℂ) = p * (((n+1)/p:ℕ):ℂ) := by exact_mod_cast (Nat.mul_div_cancel' d).symm
  rw [y,mul_assoc,mul_div_cancel₀ _ u]
  congr 1
  apply coeff_congr
  filter_upwards [Tip.near_center U,(Tip.near_center U).deriv] with z h g
  rw [Test.rate,h,g]

public lemma combined_laurent (n j : ℕ) :
    coeff (combined n) (j+1) = (-1:ℂ)^(j+1) * ((n+1:ℂ) *
      ∑ p ∈ (n+1).divisors.erase 1, ∑ U ∈ Collar.block p, Test.channel (test j) (n+1) U) := by
  rw [combined_coeff]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  rw [TracePair.Means.centers_eq,Finset.sum_image Tip.inject_central.injOn,Finset.mul_sum]
  have b := (Finset.mem_erase.mp h).2
  exact Finset.sum_congr rfl fun _ a ↦ channel_eq (Nat.dvd_of_mem_divisors b) (divisor_pos b) a _

public theorem nonfixed_channels (t : j+1 < n) :
    ∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, Test.channel (test j) n U =
      (-1:ℂ)^j * (2:ℂ)⁻¹^n * ((n+2*j+1).choose j:ℂ) / (j+1:ℂ) := by
  rcases n with _|n
  · omega
  have h := explicit_trace t
  rw [combined_laurent,pow_succ (-1:ℂ) j] at h
  have a : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have b : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have e : ((-1:ℂ)^j)^2 = 1 := by
    rw [← pow_mul,mul_comm j,pow_mul,neg_one_sq,one_pow]
  apply mul_left_cancel₀ a
  rw [← mul_div_assoc,eq_div_iff b]
  linear_combination -(-1:ℂ)^j * h -
    ((n+1:ℂ) * (j+1) *
      ∑ p ∈ (n+1).divisors.erase 1, ∑ U ∈ Collar.block p, Test.channel (test j) (n+1) U) * e

public lemma erase_bulb (t : 0 < n) (F : ℂ → ℂ) :
    (∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, Test.channel F n U) =
    (∑ U ∈ row n, Test.channel F n U) +
      (if 2 ∣ n then ∑ U ∈ Collar.block 2, Test.channel F n U else 0) := by
  have a : periods n = (n.divisors.erase 1).erase 2 := by
    ext p
    simp only [periods,Finset.mem_filter,Finset.mem_erase]
    by_cases h : p ∈ n.divisors
    · have u := Nat.pos_of_mem_divisors h
      simp only [h,true_and,and_true]
      omega
    simp [h]
  have e : 2 ∈ n.divisors.erase 1 ↔ 2 ∣ n := by simp [Nat.mem_divisors,t.ne']
  rw [row,Finset.sum_biUnion (separate n),a]
  by_cases h : 2 ∣ n
  · rw [ite_eq_left h,Finset.sum_erase_eq_sub (e.mpr h),sub_add_cancel]
  rw [ite_eq_right h,add_zero,Finset.erase_eq_of_notMem (mt e.mp h)]

/-- For every pole order j+2 the tail of the row sums is explicit. -/
public theorem laurent_sum (t : j+1 < n) :
    ∑ U ∈ row n, Test.channel (test j) n U =
      (2:ℂ)⁻¹^n / (j+1:ℂ) *
      ((-1:ℂ)^j * ((n+2*j+1).choose j:ℂ) - if 2 ∣ n then ((n/2+j).choose j:ℂ) else 0) := by
  have d := nonfixed_channels t
  have s : 0 < n := by omega
  rw [erase_bulb s,← eq_sub_iff_add_eq] at d
  rw [d]
  split_ifs with h
  · rw [bulb_block h s]
    ring
  ring

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
