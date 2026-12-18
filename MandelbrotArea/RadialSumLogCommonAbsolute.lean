module

public import MandelbrotArea.RadialSumLogCommonDivisor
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
# Absolute convergence after grouping the inverse-power coefficients by exact period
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

variable {r : ℕ → ℂ}

@[expose] public def sample (j : ℕ) (r : ℕ → ℂ) (m p : ℕ) :=
  if p ∈ m.divisors.erase 1 then row j p (m/p) * r m else 0

public lemma row_sample (j : ℕ) (r : ℕ → ℂ) (m : ℕ) :
    HasSum (sample j r m) (aggregate j m m * r m) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (s:=m.divisors.erase 1) (f:=sample j r m) (fun _ h ↦ ite_eq_right h) using 1
  rw [aggregate,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ h ↦ (ite_eq_left h).symm

public lemma finite_norm (j : ℕ) (r : ℕ → ℂ) (m : ℕ) :
    HasSum (fun p ↦ ‖sample j r m p‖)
      (∑ p ∈ m.divisors.erase 1, ‖sample j r m p‖) :=
  hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (fun _ h ↦ by rw [sample,ite_eq_right h,norm_zero])

public lemma majorant (j : ℕ) (t : ∀ m, ‖r m‖ ≤ 1) :
    ∃ B : ℝ, ∀ m, (∑' p, ‖sample j r m p‖) ≤ (m:ℝ)^2 * (3/4:ℝ)^m * B := by
  obtain ⟨B,h,y⟩ := row_bound j
  refine ⟨B,fun m ↦ ?_⟩
  have f (p : ℕ) (a : p ∈ m.divisors.erase 1) :
      ‖sample j r m p‖ ≤ m * (B * (3/4:ℝ)^m) := by
    rw [sample,ite_eq_left a,norm_mul]
    obtain ⟨l,v⟩ := Finset.mem_erase.mp a
    have b := divisor_pos v
    obtain ⟨d,e⟩ := Nat.mem_divisors.mp v
    have u := Nat.le_of_dvd (Nat.pos_of_ne_zero e) d
    have s := y p (m/p) (by omega) (Nat.div_pos u b)
    rw [Nat.mul_div_cancel' d] at s
    exact ((mul_le_of_le_one_right (norm_nonneg _) (t m)).trans s).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (by positivity))
  rw [(finite_norm _ _ _).tsum_eq]
  refine (Finset.sum_le_sum f).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have v : (m.divisors.erase 1).card ≤ m := Finset.card_erase_le.trans (Nat.card_divisors_le_self m)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) (show 0 ≤ m * (B * (3/4:ℝ)^m) by positivity)).trans_eq (by ring)

public theorem absolute (j : ℕ) (t : ∀ m, ‖r m‖ ≤ 1) :
    Summable (uncurry (sample j r)) := by
  obtain ⟨B,y⟩ := majorant j t
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  exact ⟨fun m ↦ (finite_norm j r m).summable,
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) y
      ((summable_pow_mul_geometric_of_norm_lt_one 2 (r:=(3/4:ℝ))
        (by norm_num)).mul_right B)⟩

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
