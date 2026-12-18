module

public import MandelbrotArea.RadialSumLogCommonRotations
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
# Summing the rotated measurements over every period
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

@[expose] public def filteredSample (j q : ℕ) (z : ℂ) (m p : ℕ) :=
  if p ∈ m.divisors.erase 1 then row j p (q*m/p) * z^(q*m) else 0

public theorem rotations_absolute (j : ℕ) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    Summable (uncurry (filteredSample j q z)) := by
  have i : Injective (fun m : ℕ ↦ q*m) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left h e
  have v := absolute j (r:=(z ^ ·)) fun m ↦ (norm_pow z m).trans_le
    (pow_le_one₀ (norm_nonneg _) b)
  refine Summable.of_norm_bounded (v.comp_injective (i.prodMap injective_id)).norm ?_
  rintro ⟨m,p⟩
  change ‖filteredSample j q z m p‖ ≤ ‖sample j (z ^ ·) (q*m) p‖
  rw [filteredSample]
  split_ifs with y
  · obtain ⟨u,d⟩ := Finset.mem_erase.mp y
    obtain ⟨l,t⟩ := Nat.mem_divisors.mp d
    have a : p ∈ (q*m).divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨u,Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_right l _,Nat.mul_ne_zero h.ne' t⟩⟩
    rw [sample,ite_eq_left a]
  exact (norm_zero).trans_le (norm_nonneg _)

public lemma rotated_block (j p : ℕ) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    HasSum (fun m ↦ filteredSample j q z m p) (average j p q (z^p)) := by
  by_cases t : 1 < p
  · have u : 0 < p := by omega
    let f := fun k : ℕ ↦ p*(k+1)
    have v : Injective f := fun _ _ d ↦ Nat.succ.inj (Nat.eq_of_mul_eq_mul_left u d)
    apply (v.hasSum_iff _).mp
    · have e : ‖z^p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) b
      refine (average_sum j t h e).congr_fun fun k ↦ ?_
      have a : p ∈ (p*(k+1)).divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨t.ne',Nat.mem_divisors.mpr
          ⟨dvd_mul_right _ _,(Nat.mul_pos u (Nat.succ_pos k)).ne'⟩⟩
      simp only [comp_apply,f,filteredSample,ite_eq_left a,mul_left_comm q p,
        Nat.mul_div_cancel_left _ u,← pow_mul]
    intro m d
    apply ite_eq_right
    intro e
    obtain ⟨⟨r,rfl⟩,s⟩ := Nat.mem_divisors.mp (Finset.mem_erase.mp e).2
    obtain _|r := r
    · exact s (Nat.mul_zero _)
    exact d ⟨r,rfl⟩
  simp only [average,change,ite_eq_right t,Finset.sum_const_zero,zero_div]
  refine hasSum_zero.congr_fun fun m ↦ ?_
  apply ite_eq_right
  intro a
  obtain ⟨d,v⟩ := Finset.mem_erase.mp a
  have := divisor_pos v
  omega

public theorem rotation_response (j : ℕ) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    Summable (fun p ↦ average j p q (z^p)) ∧
      HasSum (fun m ↦ aggregate j m (q*m) * z^(q*m)) (∑' p, average j p q (z^p)) := by
  have y := rotations_absolute j h b
  have r (m : ℕ) : HasSum (filteredSample j q z m) (aggregate j m (q*m) * z^(q*m)) := by
    convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
      (s:=m.divisors.erase 1) (f:=filteredSample j q z m) (fun _ e ↦ ite_eq_right e) using 1
    rw [aggregate,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ e ↦ (ite_eq_left e).symm
  have a := y.hasSum.prod_fiberwise r
  have d := y.prod_symm.hasSum.prod_fiberwise (fun p ↦ rotated_block j p h b)
  have t : ∑' p, average j p q (z^p) = ∑' i, uncurry (filteredSample j q z) i :=
    d.tsum_eq.trans (Equiv.tsum_eq (Equiv.prodComm _ _) _)
  exact ⟨d.summable,t.symm ▸ a⟩

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
