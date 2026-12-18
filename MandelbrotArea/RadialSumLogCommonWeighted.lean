module

public import MandelbrotArea.RadialSumLogCommonDerivative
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
# Absolute convergence of all endpoint derivatives after grouping periods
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

namespace Common

open Gap

@[expose] public def term (j q m p : ℕ) :=
  if p ∈ m.divisors.erase 1 then row j p (q*m/p) else 0

public lemma term_sum (j q m : ℕ) :
    HasSum (term j q m) (aggregate j m (q*m)) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (s:=m.divisors.erase 1) (f:=term j q m) (fun _ e ↦ ite_eq_right e) using 1
  exact Finset.sum_congr rfl fun _ y ↦ (ite_eq_left y).symm

public lemma term_norm (j q m : ℕ) :
    HasSum (fun p ↦ ‖term j q m p‖) (∑ p ∈ m.divisors.erase 1, ‖term j q m p‖) :=
  hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (fun _ e ↦ by rw [term,ite_eq_right e,norm_zero])

public theorem term_bound (j : ℕ) (h : 0 < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, (∑' p, ‖term j q m p‖) ≤
      (m:ℝ)^2 * B * (3/4:ℝ)^(q*m) := by
  obtain ⟨B,t,y⟩ := row_bound j
  refine ⟨B,t,fun m ↦ ?_⟩
  have f (p : ℕ) (a : p ∈ m.divisors.erase 1) :
      ‖term j q m p‖ ≤ m * (B * (3/4:ℝ)^(q*m)) := by
    rw [term,ite_eq_left a]
    obtain ⟨l,v⟩ := Finset.mem_erase.mp a
    have b := divisor_pos v
    obtain ⟨d,e⟩ := Nat.mem_divisors.mp v
    have u := Nat.le_of_dvd (Nat.pos_of_ne_zero e) d
    have i : p ∣ q*m := dvd_mul_of_dvd_right d _
    have s := y p (q*m/p) (by omega) (Nat.div_pos
      (Nat.le_of_dvd (Nat.mul_pos h (Nat.pos_of_ne_zero e)) i) b)
    rw [Nat.mul_div_cancel' i] at s
    exact s.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (by positivity))
  rw [(term_norm _ _ _).tsum_eq]
  refine (Finset.sum_le_sum f).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have v : (m.divisors.erase 1).card ≤ m :=
    Finset.card_erase_le.trans (Nat.card_divisors_le_self m)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v)
    (show 0 ≤ m * (B * (3/4:ℝ)^(q*m)) by positivity)).trans_eq (by ring)

@[expose] public def weightedTerm (j q m p : ℕ) := term j q m p * (↑(q*m):ℂ)

public theorem weighted_absolute (j : ℕ) (h : 0 < q) :
    Summable (uncurry (weightedTerm j q)) := by
  obtain ⟨B,t,a⟩ := term_bound j h
  have r := (summable_pow_mul_geometric_of_norm_lt_one 3
    (r:=(3/4:ℝ)) (by norm_num)).mul_right ((q:ℝ)*B)
  have s (m : ℕ) : HasSum (fun p ↦ ‖weightedTerm j q m p‖)
      ((∑' p, ‖term j q m p‖) * (↑(q*m):ℝ)) := by
    refine ((term_norm j q m).summable.hasSum.mul_right (↑(q*m):ℝ)).congr_fun fun p ↦ ?_
    rw [weightedTerm,norm_mul,Complex.norm_natCast]
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  refine ⟨fun m ↦ (s m).summable, r.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)⟩
  change (∑' p, ‖weightedTerm j q m p‖) ≤ _
  rw [(s m).tsum_eq,Nat.cast_mul]
  have v : (3/4:ℝ)^(q*m) ≤ (3/4)^m := pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left m h)
  exact (mul_le_mul_of_nonneg_right ((a m).trans
    (mul_le_mul_of_nonneg_left v (by positivity))) (show 0 ≤ (q:ℝ)*m by positivity)).trans_eq
      (by ring)

public theorem group_weighted (j p : ℕ) (h : 0 < q)
    (d : DifferentiableAt ℂ (fun z ↦ average j p q (z^p)) 1) :
    HasSum (fun m ↦ weightedTerm j q m p) (deriv (fun z ↦ average j p q (z^p)) 1) := by
  obtain ⟨B,t,a⟩ := term_bound j h
  refine weighted (a:=fun m ↦ term j q m p) h t ?_ ?_ d
  · exact fun m ↦ ((term_norm j q m).summable.le_tsum p (fun _ _ ↦ norm_nonneg _)).trans (a m)
  intro z b
  refine (rotated_block j p h b).congr_fun fun m ↦ ?_
  simp only [term,filteredSample,ite_mul,zero_mul]

public theorem total_weighted (j : ℕ) (h : 0 < q)
    (d : DifferentiableAt ℂ (rotationFormula j q) 1) :
    HasSum (fun m ↦ aggregate j m (q*m) * (↑(q*m):ℂ)) (deriv (rotationFormula j q) 1) := by
  obtain ⟨B,t,a⟩ := term_bound j h
  refine weighted (a:=fun m ↦ aggregate j m (q*m)) h t ?_ ?_ d
  · intro m
    rw [← (term_sum j q m).tsum_eq]
    exact (norm_tsum_le_tsum_norm (term_norm j q m).summable).trans (a m)
  intro z b
  have v := (rotation_response j h b).2
  rw [(rotations j h b).tsum_eq] at v
  exact v

public theorem by_derivatives (j : ℕ) (h : 0 < q)
    (d : DifferentiableAt ℂ (rotationFormula j q) 1)
    (b : ∀ p : ℕ, DifferentiableAt ℂ (fun z ↦ average j p q (z^p)) 1) :
    HasSum (fun p ↦ deriv (fun z ↦ average j p q (z^p)) 1)
      (deriv (rotationFormula j q) 1) := by
  have v := weighted_absolute j h
  have t := v.hasSum.prod_fiberwise (fun m ↦ (term_sum j q m).mul_right (↑(q*m):ℂ))
  have r := v.prod_symm.hasSum.prod_fiberwise (fun p ↦ group_weighted j p h (b p))
  have a : (∑' i : ℕ × ℕ, uncurry (weightedTerm j q) i.swap) = deriv (rotationFormula j q) 1 :=
    (Equiv.tsum_eq (Equiv.prodComm _ _) _).trans (t.unique (total_weighted j h d))
  exact a ▸ r

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
