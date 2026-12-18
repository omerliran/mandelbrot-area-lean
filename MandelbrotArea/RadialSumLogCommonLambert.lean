module

public import MandelbrotArea.RadialSumLogCommonDecay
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
# The Lambert transform of the actual angular velocity means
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

@[expose] public def contribution (j : ℕ) (z : ℂ) (n q : ℕ) :=
  if q ∈ n.divisors then signed j q * z^n else 0

public lemma finite_contribution (j : ℕ) (z : ℂ) (n : ℕ) :
    HasSum (fun q ↦ ‖contribution j z n q‖)
      (∑ q ∈ n.divisors, ‖contribution j z n q‖) :=
  hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (fun _ t ↦ by rw [contribution,ite_eq_right t,norm_zero])

public lemma abs_contribution (j : ℕ) (z : ℂ) (n : ℕ) :
    (∑' q, ‖contribution j z n q‖) ≤ (n:ℝ)*‖z‖^n * budget j := by
  have a (q : ℕ) (t : q ∈ n.divisors) :
      ‖contribution j z n q‖ ≤ budget j * ‖z‖^n := by
    rw [contribution,ite_eq_left t,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (signed_bound j q) (by positivity)
  have b : 0 ≤ budget j := (norm_nonneg _).trans (signed_bound j 1)
  rw [(finite_contribution j z n).tsum_eq]
  refine (Finset.sum_le_sum a).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
    (show 0 ≤ budget j * ‖z‖^n by positivity)).trans_eq (by ring)

public theorem contributions (j : ℕ) (l : ‖z‖ < 1) :
    Summable (uncurry (contribution j z)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  have s := (summable_pow_mul_geometric_of_norm_lt_one 1
    (r:=‖z‖) (by simpa using l)).mul_right (budget j)
  simp only [pow_one] at s
  exact ⟨fun n ↦ (finite_contribution j z n).summable,
    s.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (abs_contribution j z)⟩

public lemma by_return (j : ℕ) (z : ℂ) (n : ℕ) :
    HasSum (contribution j z n) (n * speed j n * z^n) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (s:=n.divisors) (f:=contribution j z n) (fun _ y ↦ ite_eq_right y) using 1
  rw [← balance,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ t ↦ (ite_eq_left t).symm

public lemma by_order (j q : ℕ) (l : ‖z‖ < 1) :
    HasSum (fun n ↦ contribution j z n q) (signed j q * z^q/(1-z^q)) := by
  cases q with
  | zero =>
    rw [pow_zero,sub_self,div_zero]
    exact hasSum_zero.congr_fun fun n ↦ by simp [contribution]
  | succ q =>
    have h := Nat.succ_pos q
    let f := fun k : ℕ ↦ (q+1)*(k+1)
    have v : Injective f := fun _ _ d ↦ Nat.succ.inj (Nat.eq_of_mul_eq_mul_left h d)
    apply (v.hasSum_iff _).mp
    · have y : ‖z^(q+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) l h.ne'
      rw [div_eq_mul_inv]
      refine ((hasSum_geometric_of_norm_lt_one y).mul_left _).congr_fun fun k ↦ ?_
      have a : q+1 ∈ ((q+1)*(k+1)).divisors := Nat.mem_divisors.mpr
        ⟨dvd_mul_right _ _,(Nat.mul_pos h (Nat.succ_pos k)).ne'⟩
      simp only [comp_apply,f,contribution,ite_eq_left a,pow_mul,pow_succ' _ k,mul_assoc]
    intro n b
    apply ite_eq_right
    intro t
    obtain ⟨⟨r,rfl⟩,s⟩ := Nat.mem_divisors.mp t
    obtain _|r := r
    · exact s (Nat.mul_zero _)
    exact b ⟨r,rfl⟩

@[expose] public def transfer (j : ℕ) (z : ℂ) :=
  ∑' n : ℕ, n * speed j n * z^n

public theorem lambert (j : ℕ) (l : ‖z‖ < 1) :
    HasSum (fun q ↦ signed j q * z^q/(1-z^q)) (transfer j z) := by
  have v := contributions j l
  have t := v.hasSum.prod_fiberwise (by_return j z)
  have r := v.prod_symm.hasSum.prod_fiberwise (fun q ↦ by_order j q l)
  have a : (∑' i : ℕ × ℕ, uncurry (contribution j z) i.swap) = transfer j z :=
    (Equiv.tsum_eq (Equiv.prodComm _ _) _).trans t.tsum_eq.symm
  exact a ▸ r

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
