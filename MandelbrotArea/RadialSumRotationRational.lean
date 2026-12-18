module

public import MandelbrotArea.RadialSumRotationEvaluation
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
# Arithmetic of the finite expressions for rotated moments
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

open LogMean.Post.Laurent (Q q_iff q_nat q_two)

public lemma rational_weight (n : ℕ) : (weight n:ℂ) ∈ Q := by
  rw [weight,Complex.ofReal_prod]
  refine Q.prod_mem fun i _ ↦ ?_
  rw [localFactor]
  push_cast
  exact Q.inv_mem (Q.add_mem Q.one_mem (Q.div_mem Q.one_mem (Q.pow_mem (q_nat _) _)))

public lemma rational_mu (n : ℕ) : LogMean.mu n ∈ Q := by
  rw [LogMean.mu]
  exact Q.intCast_mem _

public lemma rational_unitary (p d : ℕ) : unitary p d ∈ Q := by
  rw [unitary]
  split
  · exact rational_mu _
  exact Q.zero_mem

public lemma rational_coefficient (p d : ℕ) : coefficient p d ∈ Q :=
  Q.div_mem (Q.mul_mem (rational_weight _) (rational_unitary _ _)) (q_nat _)

public lemma rational_short (j n m : ℕ) : short j n m ∈ Q :=
  Q.add_mem (LogMean.Common.filtered_rational _ _ _)
    (Q.mul_mem (Q.pow_mem (Q.inv_mem q_two) _) (q_nat _))

public lemma rational_row (j k : ℕ) (t : 0 < p) : row j p k ∈ Q := by
  have y := split_row j t (dvd_mul_right p k)
  rw [Nat.mul_div_cancel_left _ t] at y
  rw [y]
  exact Q.sum_mem fun _ _ ↦ Q.mul_mem (rational_mu _) (rational_short _ _ _)

public lemma rational_combined (j n k : ℕ) : combined j n k ∈ Q := by
  refine Q.sum_mem fun p d ↦ ?_
  have v := rational_row j (n/p*k) (divisor_pos d)
  rw [coupled,LogMean.Common.rational_conj v]
  exact Q.mul_mem (Q.mul_mem (rational_unitary _ _) v) v

public lemma rational_sequence (j n k : ℕ) : sequence j n k ∈ Q :=
  Q.mul_mem (Q.mul_mem (Q.add_mem (q_nat _) Q.one_mem) (Q.pow_mem (by simp) _))
    (rational_combined _ _ _)

public lemma rational_evaluate {A : ℕ → ℂ} (h : ∀ i, A i ∈ Q) (b : z ∈ Q) (d : ℕ) :
    evaluate d A z ∈ Q := by
  induction d generalizing A with
  | zero => exact Q.mul_mem (h 0) (Q.inv_mem (Q.sub_mem Q.one_mem b))
  | succ d ih =>
    exact Q.mul_mem (Q.add_mem (h 0) (Q.mul_mem b
      (ih (A:=delta A) (fun i ↦ Q.sub_mem (h _) (h _))))) (Q.inv_mem (Q.sub_mem Q.one_mem b))

public lemma rational_polar (j p d : ℕ) : polar j p d ∈ Q := by
  by_cases h : p = 1
  · subst p
    rw [polar,principal]
    refine Q.sum_mem fun k _ ↦ ?_
    have t : coeff (regular j 1) k ∈ Q := by
      rw [main_coeff]
      exact Q.div_mem (Q.mul_mem (Q.pow_mem q_two _) (q_nat _)) (Q.pow_mem q_two _)
    rw [selected]
    split
    · rw [energy,LogMean.Common.rational_conj t]
      exact Q.mul_mem (Q.mul_mem (Q.sub_mem (q_nat _) (q_nat _)) t) t
    exact Q.zero_mem
  rw [polar_zero h]
  exact Q.zero_mem

public lemma rational_result (j n : ℕ) : result j n / (π:ℂ) ∈ Q := by
  have v : scale j / (π:ℂ) ∈ Q := by
    rw [scale,div_right_comm,neg_div,div_self (by exact_mod_cast Real.pi_ne_zero)]
    exact Q.div_mem (Q.neg_mem Q.one_mem) (Q.add_mem (q_nat _) Q.one_mem)
  have d : decay n ∈ Q := Q.inv_mem (Q.pow_mem (by simp) _)
  rw [result,add_div]
  apply Q.add_mem
  · rw [boundary,Finset.sum_div]
    refine Q.sum_mem fun p _ ↦ ?_
    rw [mul_div_assoc,mul_div_right_comm]
    exact Q.mul_mem (rational_coefficient _ _) (Q.mul_mem v (rational_polar _ _ _))
  rw [mul_div_right_comm,mul_div_assoc]
  exact Q.mul_mem (Q.mul_mem (rational_weight _) v)
    (Q.mul_mem d (rational_evaluate (rational_sequence j n) d _))

public theorem inverse_rational (j : ℕ) :
    ∃ r : ℚ, HasSum (group (inverseMoment j)) ((r:ℂ) * π) := by
  have v : inverseValue j / (π:ℂ) ∈ Q := by
    rw [inverseValue,Finset.sum_div]
    exact Q.sum_mem fun _ _ ↦ rational_result _ _
  obtain ⟨r,e⟩ := q_iff.mp v
  refine ⟨r,?_⟩
  rw [e,div_mul_cancel₀ _ (by exact_mod_cast Real.pi_ne_zero)]
  exact inverse_evaluation j

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
