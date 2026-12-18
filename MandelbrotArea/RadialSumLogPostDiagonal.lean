module

public import MandelbrotArea.RadialSumLogPostPrimitive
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
# Closed diagonal formulas for all component periods together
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

namespace Post

open Gap

@[expose] public def total (m n : ℕ) :=
  ∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, coeff (model m U) (n/p)

public lemma entry_sum (d : p ∈ (n+1).divisors.erase 1) (b : U ∈ Collar.block p)
    (h : n = m+j) :
    coeff (model m U) ((n+1)/p) = (-1:ℂ)^j * Test.channel (Gap.test j) (n+1) U := by
  obtain ⟨u,t⟩ := Finset.mem_erase.mp d
  have z := Nat.dvd_of_mem_divisors t
  have v := divisor_pos t
  have a := Collar.mem_block.mp b
  have s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) z) v
  have e : period U * ((n+1)/p-1+1) = m+j+1 := by
    rw [a,Nat.sub_add_cancel s,Nat.mul_div_cancel' z,h]
  have r := model_coeff (by omega : 1 < period U) e
  rwa [Nat.sub_add_cancel s,← show (n+1)/period U-1 = (n+1)/p-1 by rw [a]] at r

public theorem combined_total (h : n = m+j) :
    coeff (Gap.combined n) (j+1) = -(n+1:ℂ) * total m (n+1) := by
  rw [combined_laurent,pow_succ,total,Finset.mul_sum,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p t ↦ Finset.sum_congr rfl fun U b ↦ ?_
  rw [entry_sum t b h]
  ring

public theorem positive (t : 0 < m) (j : ℕ) :
    total m (m+j+1) =
      (2:ℂ)⁻¹^(m+j+1) * ((m+j+1+2*j+1).choose j:ℂ) / (j+1:ℂ) := by
  have h := explicit_trace (by omega : j+1 < m+j+1)
  rw [combined_total (m:=m) rfl] at h
  have a : ((m+j:ℕ)+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+j)
  have b : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  apply mul_left_cancel₀ a
  rw [← mul_div_assoc,eq_div_iff b]
  linear_combination -h

public theorem logarithmic (n : ℕ) :
    (n+1:ℂ) * total 0 (n+1) =
      (2:ℂ)⁻¹^(n+1) * ((n+1+2*n+1).choose n:ℂ) -
        (2:ℂ)^(n+1) + (3/2:ℂ)^(n+1) := by
  have h := wall n
  rw [combined_total (m:=0) (Nat.zero_add n).symm] at h
  linear_combination -h

public lemma low (m : ℕ) : total m 1 = 0 := by simp [total]
public lemma zero (m : ℕ) : total m 0 = 0 := by simp [total]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
