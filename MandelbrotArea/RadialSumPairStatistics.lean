module

public import MandelbrotArea.RadialSumPairCovariance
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
# Exact rational first and second moments and the conjugate variance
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
variable {I : Type} [Fintype I] {v : I → ℂ}

public theorem powers_one (s : ∑ i, v i = 0) : powers v 1 = 0 := by
  rw [expand]
  apply Finset.sum_eq_zero
  intro a _
  have z : symmetric v a = 0 := by
    simp only [symmetric,sample,Fin.prod_univ_one]
    exact average_zero s _
  rw [z,zero_pow (by decide : 2 ≠ 0)]

public theorem powers_two (s : ∑ i, v i = 0) :
    (Fintype.card I - 1:ℂ) * powers v 2 =
      ((Fintype.card I).factorial:ℂ)^2 * (∑ j, v j ^ 2)^2 := by
  have h := covariance v s
  rw [Fintype.card_prod,Fintype.card_perm,Nat.cast_mul] at h
  simpa only [powers,sq] using h

@[expose] public def squareSum (v : I → ℂ) :=
  ∑ h : Equiv.Perm I × Equiv.Perm I, ‖pairing v h‖^2

public theorem variance (s : ∑ i, v i = 0) :
    (Fintype.card I - 1:ℝ) * squareSum v =
      ((Fintype.card I).factorial:ℝ)^2 * size v ^ 2 := by
  have a : ∑ i, conj (v i) = 0 := by rw [← map_sum,s,map_zero]
  have h := covariance v a
  have y (h : Equiv.Perm I × Equiv.Perm I) :
      pairing (fun i ↦ conj (v i)) h = conj (pairing v h) := by
    simp only [pairing,map_sum,map_mul]
  rw [Fintype.card_prod,Fintype.card_perm,Nat.cast_mul,← sq] at h
  apply Complex.ofReal_injective
  simp only [y,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  simpa only [squareSum,size,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one] using h

public theorem local_one (t : 0 < p) (u : 0 < k) (d : 2 < p*k) :
    Arithmetic.localData p k 1 = 0 := by
  apply Rat.cast_injective (α:=ℂ)
  rw [Arithmetic.localData,Rat.cast_mul,
    Arithmetic.compute (column k) (Arithmetic.power_trace p k) (Arithmetic.count_eq p),
    powers_one (sum_zero t u d),mul_zero,Rat.cast_zero]

public theorem local_two (t : 0 < p) (u : 0 < k) (d : 2 < p*k) :
    (Arithmetic.count p - 1:ℚ) * Arithmetic.localData p k 2 =
      ((Arithmetic.count p).factorial:ℚ)^2 *
      ((k:ℚ) * Arithmetic.residue p (Arithmetic.jet p k ^ 2))^2 := by
  apply Rat.cast_injective (α:=ℂ)
  rw [Arithmetic.localData]
  push_cast
  rw [Arithmetic.compute (column k) (Arithmetic.power_trace p k) (Arithmetic.count_eq p),
    Arithmetic.count_eq,Arithmetic.power_trace,mul_left_comm,powers_two (sum_zero t u d)]
  ring

public theorem power_bound (s : ∑ i, v i = 0) (b : 1 ≤ Fintype.card I) (j : ℕ) :
    (Fintype.card I - 1:ℝ) * ‖powers v (j+2)‖ ≤
      ((Fintype.card I).factorial:ℝ)^2 * size v ^ (j+2) := by
  have h : ‖powers v (j+2)‖ ≤ size v ^ j * squareSum v := by
    rw [powers,squareSum,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    rw [norm_pow,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (pairing_le v h) _)
      (sq_nonneg _)
  have d : 0 ≤ (Fintype.card I - 1:ℝ) := sub_nonneg.mpr (by exact_mod_cast b)
  refine (mul_le_mul_of_nonneg_left h d).trans_eq ?_
  rw [mul_left_comm,variance s,pow_add]
  ring

public theorem local_bound (t : 0 < p) (u : 0 < k) (d : 2 < p*k)
    (b : 1 ≤ Arithmetic.count p) (j : ℕ) :
    (Arithmetic.count p - 1:ℝ) * (Arithmetic.localData p k (j+2):ℝ) ≤
      ((Arithmetic.count p).factorial:ℝ)^2 * contribution p k ^ (j+2) := by
  have a : ‖(Arithmetic.localData p k (j+2):ℂ)‖ =
      (k:ℝ)^(j+2) * ‖powers (column (p:=p) k) (j+2)‖ := by
    rw [Arithmetic.localData,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Arithmetic.compute (column k) (Arithmetic.power_trace p k) (Arithmetic.count_eq p),
      norm_mul,norm_pow,Complex.norm_natCast]
  have h : (Arithmetic.localData p k (j+2):ℝ) ≤ ‖(Arithmetic.localData p k (j+2):ℂ)‖ := by
    rw [Complex.norm_ratCast]
    exact le_abs_self _
  have l : 0 ≤ (Arithmetic.count p - 1:ℝ) := sub_nonneg.mpr (by exact_mod_cast b)
  refine (mul_le_mul_of_nonneg_left h l).trans ?_
  rw [a,mul_left_comm,Arithmetic.count_eq,contribution,mul_pow,mul_left_comm _ ((k:ℝ)^_)]
  exact mul_le_mul_of_nonneg_left (power_bound (sum_zero t u d)
    ((Arithmetic.count_eq p) ▸ b) j) (by positivity)

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
