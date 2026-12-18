module

public import MandelbrotArea.RadialSumLogCubicEnergy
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
# A convergent decomposition of the quadratic chart loss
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

namespace Cubic

open scoped Classical

@[expose] public def chargeAt (U : ↑components) (n : ℕ) :=
  if U ∈ row n then charge (Test.channel lens n U) else 0

public lemma charge_nonneg (U : ↑components) (n : ℕ) : 0 ≤ chargeAt U n := by
  unfold chargeAt
  split_ifs
  · exact charge_pos _
  exact le_rfl

public lemma column (U : ↑components) :
    Summable (chargeAt U) ∧ (∑' n, chargeAt U n) ≤ Tip.amount U := by
  by_cases h : 2 < period U
  · have e := bound (by omega : 1 < period U)
    have s := summable_of_sum_range_le (fun _ ↦ charge_pos _) e
    have j : Function.Injective (fun k : ℕ ↦ period U * (k+1)) := by
      intro i m d
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (period_pos U) d)
    have t : HasSum (chargeAt U) (∑' i, charge (Test.entry lens U i)) := by
      apply (j.hasSum_iff ?_).mp
      · refine s.hasSum.congr_fun fun i ↦ ?_
        have v := period_pos U
        have u := (row_iff (U:=U)).mpr ⟨h,dvd_mul_right (period U) (i+1),
          Nat.mul_pos v (Nat.succ_pos i)⟩
        rw [comp_apply,chargeAt,ite_eq_left u,Test.channel,Nat.mul_div_cancel_left _ v,
          Nat.add_sub_cancel]
      intro n y
      apply ite_eq_right
      intro d
      obtain ⟨_,l,r⟩ := row_iff.mp d
      have u := Nat.div_pos (Nat.le_of_dvd r l) (period_pos U)
      exact y ⟨n / period U - 1,by dsimp; rw [Nat.sub_add_cancel u,Nat.mul_div_cancel' l]⟩
    refine ⟨t.summable,?_⟩
    rw [t.tsum_eq,Tip.amount,ite_eq_left (show 3 ≤ period U by omega)]
    exact Real.tsum_le_of_sum_range_le (fun _ ↦ charge_pos _) e
  have u : chargeAt U = fun _ ↦ 0 := by
    funext n
    exact ite_eq_right fun v ↦ h (row_iff.mp v).1
  simp [u,Tip.amount,show ¬ 3 ≤ period U by omega]

public theorem total : Summable (uncurry chargeAt) := by
  apply (summable_prod_of_nonneg (fun x ↦ charge_nonneg x.1 x.2)).mpr
  exact ⟨fun U ↦ (column U).1,Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg (fun _ ↦ charge_nonneg _ _)) (fun U ↦ (column U).2)
    Tip.amounts.summable⟩

@[expose] public def excess (U : ↑components) := Tip.amount U - ∑' n, chargeAt U n

public theorem excess_nonneg (U : ↑components) : 0 ≤ excess U := sub_nonneg.mpr (column U).2

public theorem excess_sum : HasSum excess
    (volume.real attracting - 7*π/16 - ∑' x, uncurry chargeAt x) := by
  rw [total.tsum_prod]
  exact Tip.amounts.sub total.prod.hasSum

@[expose] public def cube (n : ℕ) :=
  ∑ U ∈ row n, ‖Test.channel lens n U‖^3

public theorem cube_sum : HasSum (fun n ↦ π/3 * cube n)
    ((∑' x, uncurry chargeAt x) - ∑' x, uncurry (Test.energy lens) x) := by
  let f (U : ↑components) (n : ℕ) := chargeAt U n - Test.energy lens U n
  have t : Summable (uncurry f) := total.sub (Test.total lens_admissible)
  rw [← Summable.tsum_sub total (Test.total lens_admissible)]
  change HasSum _ (∑' x, uncurry f x)
  rw [t.tsum_prod]
  simp only [Function.uncurry]
  rw [← t.tsum_comm]
  refine t.prod_symm.prod.hasSum.congr_fun fun n ↦ ?_
  have e : HasSum (fun U ↦ f U n) (π/3 * cube n) := by
    rw [cube,Finset.mul_sum]
    have g (U : ↑components) (u : U ∉ row n) : f U n = 0 := by
      simp [f,chargeAt,Test.energy,u]
    convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=row n)
      (f:=fun U ↦ f U n) g using 1
    refine Finset.sum_congr rfl fun U h ↦ ?_
    simp only [f,chargeAt,Test.energy,ite_eq_left h,charge]
    ring
  exact e.tsum_eq.symm

public theorem losses : (∑' U, Test.leftover lens U) =
    (∑' n, π/3 * cube n) + ∑' U, excess U := by
  rw [(Test.chart_part lens_admissible).tsum_eq,cube_sum.tsum_eq,excess_sum.tsum_eq]
  ring

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
