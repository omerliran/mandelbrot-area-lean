module

public import MandelbrotArea.RadialSumLogDilog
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
# Nonnegative chart and variance remainders for the logarithmic projection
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

open scoped Classical

@[expose] public def energy (U : ↑components) (n : ℕ) :=
  if U ∈ row n then π * ‖channel n U‖^2 else 0

public lemma nonneg (U : ↑components) (n : ℕ) : 0 ≤ energy U n := by
  unfold energy
  split_ifs <;> positivity

public lemma column (U : ↑components) :
    Summable (energy U) ∧ (∑' n, energy U n) ≤ Tip.amount U := by
  by_cases h : 2 < period U
  · have e := entries (by omega : 1 < period U)
    have j : Function.Injective (fun k : ℕ ↦ period U * (k+1)) := by
      intro i m d
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (period_pos U) d)
    have t : HasSum (energy U) (∑' i, π * ‖entry U i‖^2) := by
      apply (j.hasSum_iff ?_).mp
      · refine e.1.hasSum.congr_fun fun i ↦ ?_
        have v := period_pos U
        have u := (row_iff (U:=U)).mpr ⟨h,dvd_mul_right (period U) (i+1),
          Nat.mul_pos v (Nat.succ_pos i)⟩
        rw [comp_apply,energy,ite_eq_left u,channel,Nat.mul_div_cancel_left _ v,
          Nat.add_sub_cancel]
      intro n y
      apply ite_eq_right
      intro d
      obtain ⟨_,l,r⟩ := row_iff.mp d
      have s := Nat.div_pos (Nat.le_of_dvd r l) (period_pos U)
      exact y ⟨n / period U - 1,by dsimp; rw [Nat.sub_add_cancel s,Nat.mul_div_cancel' l]⟩
    exact ⟨t.summable,by rw [t.tsum_eq,Tip.amount,ite_eq_left (show 3 ≤ period U by omega)]; exact e.2⟩
  have u : energy U = fun _ ↦ 0 := by
    funext n
    exact ite_eq_right fun v ↦ h (row_iff.mp v).1
  simp [u,Tip.amount,show ¬ 3 ≤ period U by omega]

public theorem total : Summable (uncurry energy) := by
  apply (summable_prod_of_nonneg (fun x ↦ nonneg x.1 x.2)).mpr
  exact ⟨fun U ↦ (column U).1,Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg (fun _ ↦ nonneg _ _)) (fun U ↦ (column U).2)
    Tip.amounts.summable⟩

@[expose] public def leftover (U : ↑components) := Tip.amount U - ∑' n, energy U n

public theorem leftover_nonneg (U : ↑components) : 0 ≤ leftover U :=
  sub_nonneg.mpr (column U).2

public theorem chart_part : HasSum leftover
    (volume.real attracting - 7*π/16 - ∑' x, uncurry energy x) := by
  rw [total.tsum_prod]
  exact Tip.amounts.sub total.prod.hasSum

@[expose] public def variation (n : ℕ) :=
   ∑ U ∈ row n, ‖channel n U - (mean n : ℂ)‖^2

public lemma variation_nonneg (n : ℕ) : 0 ≤ variation n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public theorem row_variance (n : ℕ) :
    ∑ U ∈ row n, ‖channel n U‖^2 = mass n + variation n := by
  have e := congrArg Complex.re (row_mean n)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,mul_zero,sub_zero] at e
  have t (x : ℂ) : ‖x - (mean n:ℂ)‖^2 = ‖x‖^2 + mean n ^ 2 - 2*x.re * mean n := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp only [mass,variation,t,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,e]
  ring

public theorem finite_row (n : ℕ) :
    HasSum (fun U ↦ energy U n) (π * (mass n + variation n)) := by
  rw [← row_variance,Finset.mul_sum]
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=row n)
    (f:=fun U ↦ energy U n) (fun U h ↦ ite_eq_right h) using 1
  exact Finset.sum_congr rfl fun U h ↦ (ite_eq_left h).symm

public theorem variances : HasSum (fun n ↦ π * variation n)
    ((∑' x, uncurry energy x) - π * value) := by
  have t : HasSum (fun n ↦ π * (mass n + variation n)) (∑' x, uncurry energy x) := by
    rw [total.tsum_prod]
    simp only [Function.uncurry]
    rw [← total.tsum_comm]
    exact total.prod_symm.prod.hasSum.congr_fun fun n ↦ (finite_row n).tsum_eq.symm
  exact (t.sub (masses.mul_left π)).congr_fun fun _ ↦ by ring

public theorem area_parts : volume.real attracting =
    7*π/16 + π * value + (∑' n, π * variation n) + ∑' U, leftover U := by
  rw [chart_part.tsum_eq,variances.tsum_eq]
  ring

public theorem unweighted_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((7*π/16 + π * value + (∑' n, π * variation n) +
        ∑' U, leftover U : ℝ) : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,area_parts]

end LogMean

end
end MandelbrotArea.Periods.RadialSum
