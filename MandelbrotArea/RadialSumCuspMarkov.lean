module

public import MandelbrotArea.RadialSumCuspCoin
public import MandelbrotArea.RadialSumCuspWeight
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
# A polynomial lower bound on every nonzero mode
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

variable {L : ℕ}

public lemma cutoff (t : q.Prime) (e : 0 < j) (u : 0 < L) (b : 2*mean q ≤ L) :
    1/2 ≤ ∑ m ∈ Finset.range (L*j), prob q j m := by
  let f := fun m ↦ if m < L*j then (↑(L*j):ℝ)*prob q j m else 0
  have a : HasSum f ((↑(L*j):ℝ)*(∑ m ∈ Finset.range (L*j), prob q j m)) := by
    rw [Finset.mul_sum]
    have v : ∑ m ∈ Finset.range (L*j), f m =
        ∑ m ∈ Finset.range (L*j), (↑(L*j):ℝ)*prob q j m :=
      Finset.sum_congr rfl (fun m h ↦ ite_eq_left (Finset.mem_range.mp h))
    rw [← v]
    exact hasSum_sum_of_ne_finset_zero (fun m h ↦ ite_eq_right (mt Finset.mem_range.mpr h))
  have i := (prob_sum t e).mul_left (↑(L*j):ℝ)
  have v := a.add (mean_sum t e)
  have h (m : ℕ) : (↑(L*j):ℝ)*prob q j m ≤ f m + (m:ℝ)*prob q j m := by
    have g := prob_nonneg t.pos j m
    unfold f
    split
    · exact le_add_of_nonneg_right (by positivity)
    next z =>
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt z)) g
  have g := hasSum_le h i v
  rw [Nat.cast_mul] at g
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)*j)
  linarith only [g,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) j)]

public lemma prob_square (q j m : ℕ) : prob q j m ^ 2 ≤ energy q j m := by
  rw [prob,energy,mul_pow]
  by_cases h : j ≤ m
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases Nat.eq_zero_or_pos m with rfl|t
    · simp
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast h))
  simp [coin,binom,h]

public theorem energy_lower (t : q.Prime) (e : 0 < j) (u : 0 < L) (b : 2*mean q ≤ L) :
    1/4 ≤ (↑(L*j):ℝ) * ∑ m ∈ Finset.range (L*j), energy q j m := by
  have y := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L*j)) (fun _ ↦ (1:ℝ)) (prob q j)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at y
  have h := (pow_le_pow_left₀ (by norm_num) (cutoff t e u b) 2).trans y
  rw [show (1/2:ℝ)^2=1/4 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ ↦ prob_square q j m))
    (by positivity))

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
