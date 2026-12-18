module

public import MandelbrotArea.RadialSumPairCritical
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
# The permutation covariance for centered charts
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

open scoped Classical
variable {I : Type} [Fintype I] {v w : I → ℂ}

@[expose] public def averageEntry (v : I → ℂ) (i : I) :=
  ∑ σ : Equiv.Perm I, v (σ i)

public theorem flat (v : I → ℂ) (i j : I) : averageEntry v i = averageEntry v j := by
  have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ : Equiv.Perm I ↦ v (σ i))
  have e (σ : Equiv.Perm I) : Equiv.mulRight (Equiv.swap i j) σ i = σ j := by
    change (σ * Equiv.swap i j) i = _
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  simp only [e] at h
  exact h.symm

public theorem averageEntry_eq (v : I → ℂ) (i : I) :
    (Fintype.card I:ℂ) * averageEntry v i =
      Fintype.card (Equiv.Perm I) * ∑ j, v j := by
  have e (j : I) : averageEntry v j = averageEntry v i := flat v j i
  have h : ∑ j, averageEntry v j = (Fintype.card I:ℂ) * averageEntry v i := by
    rw [Finset.sum_congr rfl (fun j _ ↦ e j),Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← h]
  unfold averageEntry
  rw [Finset.sum_comm]
  simp only [Equiv.sum_comp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

public theorem average_zero (s : ∑ i, v i = 0) (i : I) : averageEntry v i = 0 := by
  have b := averageEntry_eq v i
  rw [s,mul_zero] at b
  exact (mul_eq_zero.mp b).resolve_left (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne')

@[expose] public def gram (v w : I → ℂ) (i j : I) :=
  ∑ σ : Equiv.Perm I, v (σ i) * w (σ j)

public theorem off_diag (v w : I → ℂ) {i j l : I} (a : i ≠ j) (b : i ≠ l) :
    gram v w i j = gram v w i l := by
  have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap j l))
    (fun σ : Equiv.Perm I ↦ v (σ i) * w (σ j))
  have e (σ : Equiv.Perm I) (t : I) :
      Equiv.mulRight (Equiv.swap j l) σ t = σ (Equiv.swap j l t) := rfl
  simp only [e,Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_left] at h
  exact h.symm

public theorem gram_off (v : I → ℂ) (s : ∑ j, w j = 0) {i j : I} (a : i ≠ j) :
    (Fintype.card I - 1:ℂ) * gram v w i j = -gram v w i i := by
  have z : ∑ l, gram v w i l = 0 := by
    unfold gram
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Equiv.sum_comp,s,mul_zero,Finset.sum_const_zero]
  have d : ∑ l ∈ Finset.univ.erase i, gram v w i l = -gram v w i i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),z,zero_sub]
  rw [← d,Finset.sum_congr rfl (fun l h ↦ off_diag v w (Finset.mem_erase.mp h).1.symm a),
    Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),Nat.cast_one]

public theorem contract (v : I → ℂ) (s : ∑ j, w j = 0) (σ : Equiv.Perm I) (i : I) :
    (Fintype.card I - 1:ℂ) * (∑ j, w (σ j) * gram v w i j) =
      Fintype.card (Equiv.Perm I) * (∑ j, v j * w j) * w (σ i) := by
  have e (j : I) :
      (Fintype.card I - 1:ℂ) * (w (σ j) * gram v w i j) =
      (if i = j then (Fintype.card I:ℂ) * gram v w i i * w (σ j) else 0) -
        w (σ j) * gram v w i i := by
    by_cases b : i = j
    · subst j
      rw [ite_eq_left rfl]
      ring
    rw [ite_eq_right b,mul_left_comm,gram_off v s b]
    ring
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun j _ ↦ e j),Finset.sum_sub_distrib,
    Fintype.sum_ite_eq,← Finset.sum_mul,Equiv.sum_comp σ w,s,zero_mul,sub_zero]
  exact congrArg (· * w (σ i)) (averageEntry_eq (fun j ↦ v j * w j) i)

public theorem expand_pair (v w : I → ℂ) (σ : Equiv.Perm I) :
    (∑ τ : Equiv.Perm I, pairing v (σ,τ) * pairing w (σ,τ)) =
      ∑ i, v (σ i) * ∑ j, w (σ j) * gram v w i j := by
  unfold pairing
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gram,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

public theorem covariance (v : I → ℂ) (s : ∑ j, w j = 0) :
    (Fintype.card I - 1:ℂ) *
        (∑ h : Equiv.Perm I × Equiv.Perm I, pairing v h * pairing w h) =
      Fintype.card (Equiv.Perm I × Equiv.Perm I) * (∑ j, v j * w j)^2 := by
  have e (σ : Equiv.Perm I) :
      (Fintype.card I - 1:ℂ) *
          (∑ τ : Equiv.Perm I, pairing v (σ,τ) * pairing w (σ,τ)) =
        Fintype.card (Equiv.Perm I) * (∑ j, v j * w j)^2 := by
    rw [expand_pair,Finset.mul_sum]
    let A := (Fintype.card (Equiv.Perm I):ℂ) * (∑ j, v j * w j)
    have b (i : I) :
        (Fintype.card I - 1:ℂ) * (v (σ i) * ∑ j, w (σ j) * gram v w i j) =
        A * (v (σ i) * w (σ i)) := by
      rw [mul_left_comm,contract v s]
      unfold A
      ring
    rw [Finset.sum_congr rfl (fun i _ ↦ b i),← Finset.mul_sum,
      Equiv.sum_comp σ (fun i ↦ v i * w i)]
    unfold A
    ring
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_congr rfl (fun σ _ ↦ e σ),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,mul_assoc]

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
