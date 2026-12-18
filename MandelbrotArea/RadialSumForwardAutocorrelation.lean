module

public import MandelbrotArea.RadialSumForwardMobius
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
# The divisibility law for the inverse coefficient pairs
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

@[expose] public def restricted (p r : ℕ) := if r ∣ p then mu (p/r) else 0

public lemma restricted_row (j k : ℕ) (e : p ∈ n.divisors) :
    row j p (n/p*k) = ∑ r ∈ n.divisors, restricted p r * Rotation.short j r (n*k) := by
  have d := Nat.dvd_of_mem_divisors e
  have a : p.divisors ⊆ n.divisors := fun i l ↦ Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors l).trans d,(Nat.mem_divisors.mp e).2⟩
  rw [←Finset.sum_subset a,show n/p*k = n*k/p by rw [mul_comm n,mul_comm (n/p),Nat.mul_div_assoc _ d],split_row j (divisor_pos e)
    (dvd_mul_of_dvd_left d k)]
  · exact Finset.sum_congr rfl fun i l ↦ by rw [restricted,ite_eq_left (Nat.dvd_of_mem_divisors l)]
  intro i _ l
  rw [restricted,ite_eq_right (fun b ↦ l (Nat.mem_divisors.mpr ⟨b,(divisor_pos e).ne'⟩)),zero_mul]

public lemma pair_entry (p d r s : ℕ) :
    Rotation.unitary p d * restricted p r * conj (restricted p s) = pairWeight p d r s := by
  by_cases b : r ∣ p <;> by_cases e : s ∣ p <;> simp [restricted,pairWeight,b,e,mu]

public lemma expanded (j k : ℕ) (e : p ∈ n.divisors) :
    coupled j k p (n/p) =
      ∑ r ∈ n.divisors, ∑ s ∈ n.divisors, pairWeight p (n/p) r s *
        Rotation.short j r (n*k) * conj (Rotation.short j s (n*k)) := by
  rw [coupled,restricted_row _ _ e,map_sum,Finset.mul_sum _ _ (Rotation.unitary p (n/p)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul,←pair_entry]
  ring

@[expose] public def channel (j n k r : ℕ) := mu (n/r) * Rotation.short j r (n*k)

public theorem autocorrelation (j n k : ℕ) :
    combined j n k = ∑ r ∈ n.divisors, ∑ s ∈ n.divisors,
      if n ∣ r*s then channel j n k r * conj (channel j n k s) else 0 := by
  rw [combined,Finset.sum_congr rfl (fun _ e ↦ expanded j k e),Finset.sum_comm]
  refine Finset.sum_congr rfl fun r u ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s t ↦ ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,pair_sum u t]
  split
  · simp only [channel,map_mul,mu,map_intCast]
    ring
  ring

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
