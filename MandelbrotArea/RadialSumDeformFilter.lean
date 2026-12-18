module

public import MandelbrotArea.RadialSumDeformRadius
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
# The exact arithmetic selector produced by a relative rotation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

@[expose] public def selector (p q : ℕ) : ℂ := Rotation.unitary p q / (q:ℂ)^2

public lemma selector_bound (p q : ℕ) : ‖selector p q‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl|t
  · simp [selector]
  rw [selector,norm_div,norm_pow,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast t))).trans (unitary_bound _ _)

public lemma select_one (p : ℕ) : selector p 1 = 1 := by
  simp [selector,Rotation.unitary,LogMean.mu]

public lemma select_zero (p : ℕ) : selector p 0 = 0 := by simp [selector]

public lemma unitary_mul (p q k : ℕ) : Rotation.unitary p (q*k) = Rotation.unitary p q * Rotation.unitary (p*q) k := by
  by_cases b : Nat.Coprime q k
  · simp only [Rotation.unitary,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    have u : Nat.Coprime k q := b.symm
    have t : LogMean.mu (q*k) = LogMean.mu q * LogMean.mu k := by
      rw [LogMean.mu,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime b,Int.cast_mul]
      rfl
    rw [t]
    split_ifs <;> first | solve | simp | tauto
  have t : LogMean.mu (q*k) = 0 := by
    by_contra h
    exact b (Nat.coprime_of_squarefree_mul (mu_support h))
  have u : ¬Nat.Coprime k q := fun e ↦ b e.symm
  simp [Rotation.unitary,t,Nat.coprime_mul_iff_right,u]

public lemma coefficient_mul (p q k : ℕ) :
    Rotation.coefficient p (q*k) / (↑(q*k):ℂ) =
      selector p q * (Rotation.coefficient (p*q) k / k) := by
  rw [Rotation.coefficient,Rotation.coefficient,selector,unitary_mul,← mul_assoc p q k,
    Nat.cast_mul,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,
    mul_inv,← inv_pow]
  ring

public theorem multiple_sum (t : 0 < p) (q : ℕ) :
    HasSum (fun d : ℕ ↦ if q ∣ d then Rotation.coefficient p d / d else 0)
      (selector p q * ((π:ℂ)^2/15)) := by
  rcases Nat.eq_zero_or_pos q with rfl|h
  · have b (d : ℕ) : (if 0 ∣ d then Rotation.coefficient p d / d else 0) = 0 := by
      cases d <;> simp
    simp_rw [b,select_zero,zero_mul]
    exact hasSum_zero
  have v : Injective (fun k ↦ q*k) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left h e
  refine (v.hasSum_iff ?_).mp (((Rotation.atom (Nat.mul_pos t h)).mul_left (selector p q)).congr_fun ?_)
  · intro i u
    exact ite_eq_right (fun l ↦ u (show ∃ k, q*k=i from by
      obtain ⟨k,rfl⟩ := l
      exact ⟨_,rfl⟩))
  intro k
  rw [comp_apply,ite_eq_left (dvd_mul_right q k),coefficient_mul]

@[expose] public def multiplier (p : ℕ) (v : ℂ) := selector p (orderOf (v^p))

public theorem rotated_sum (t : 0 < p) (v : ℂ) :
    HasSum (fun d : ℕ ↦ if v^(p*d) = 1 then Rotation.coefficient p d / d else 0)
      (multiplier p v * ((π:ℂ)^2/15)) := by
  refine (multiple_sum t _).congr_fun fun d ↦ ?_
  simp only [pow_mul,orderOf_dvd_iff_pow_eq_one]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
