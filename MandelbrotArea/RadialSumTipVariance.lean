module

public import MandelbrotArea.RadialSumTipUpper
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
# Separating the exact holomorphic mean from the variance and the remaining chart energy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Tip

open RadialSum.Affine Spectrum Susceptibility

open scoped Classical

@[expose] public def amount (U : ↑components) := if 3 ≤ period U then volume.real U.val else 0

public theorem amounts : HasSum amount (volume.real attracting - 7*π/16) := by
  have t : HasSum (fun U : ↑components ↦ if period U = 2 then volume.real U.val else 0)
      (π/16) := by
    have e := Collar.area_block 2
    rw [area,layer_two,Interior.bulb_area] at e
    rw [e]
    convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=Collar.block 2)
      (f:=fun U ↦ if period U = 2 then volume.real U.val else 0)
      (fun U h ↦ ite_eq_right (mt Collar.mem_block.mpr h)) using 1
    exact Finset.sum_congr rfl fun U h ↦ (ite_eq_left (Collar.mem_block.mp h)).symm
  rw [show volume.real attracting - 7*π/16 = volume.real attracting - 3*π/8 - π/16 by ring]
  refine (rest_total.sub t).congr_fun fun U ↦ ?_
  have p := period_pos U
  simp only [Affine.rest,amount,← only_first]
  split_ifs <;> first | omega | ring

@[expose] public def energy (U : ↑components) (n : ℕ) :=
  if U ∈ families (n+3) then π * ‖signal n U‖^2 else 0

public lemma energy_nonneg (U : ↑components) (n : ℕ) : 0 ≤ energy U n := by
  unfold energy
  split_ifs <;> positivity

public lemma amount_nonneg (U : ↑components) : 0 ≤ amount U := by
  unfold amount
  split_ifs <;> positivity

public theorem energy_le (U : ↑components) (n : ℕ) :
    energy U n ≤ amount U * rate n := by
  have a := amount_nonneg U
  have r : 0 ≤ rate n := by unfold rate; positivity
  by_cases h : U ∈ families (n+3)
  · rw [energy,ite_eq_left h,signal,amount]
    split_ifs
    · exact (channel_bound h).trans_eq (mul_comm _ _)
    simp
  rw [energy,ite_eq_right h]
  exact mul_nonneg a r

public lemma finite_column (U : ↑components) : Summable (energy U) :=
  Summable.of_nonneg_of_le (energy_nonneg U) (energy_le U)
    (rate_total.summable.mul_left (amount U))

public theorem energies : Summable (uncurry energy) :=
  Summable.of_nonneg_of_le (fun x ↦ energy_nonneg x.1 x.2) (fun x ↦ energy_le x.1 x.2)
    (summable_mul_of_summable_norm amounts.summable.norm rate_total.summable.norm)

@[expose] public def leftover (U : ↑components) := amount U - ∑' n, energy U n

public theorem leftover_nonneg (U : ↑components) :
    amount U / 4 ≤ leftover U := by
  have t := (finite_column U).tsum_le_tsum (energy_le U) (rate_total.summable.mul_left (amount U))
  rw [(rate_total.mul_left (amount U)).tsum_eq] at t
  unfold leftover
  linarith

public theorem chart_part : HasSum leftover
    (volume.real attracting - 7*π/16 - ∑' x, uncurry energy x) := by
  rw [energies.tsum_prod]
  exact amounts.sub energies.prod.hasSum

public theorem finite_row (n : ℕ) :
    HasSum (fun U ↦ energy U n) (π * density n) := by
  rw [density,Finset.mul_sum]
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=families (n+3)) (f:=fun U ↦ energy U n)
    (fun U h ↦ ite_eq_right h) using 1
  exact Finset.sum_congr rfl fun U h ↦ (ite_eq_left h).symm

public theorem variances : HasSum (fun n ↦ π * variation n)
    ((∑' x, uncurry energy x) - π * (4001/(8*127^3))) := by
  have t : HasSum (fun n ↦ π * density n) (∑' x, uncurry energy x) := by
    rw [energies.tsum_prod]
    simp only [Function.uncurry]
    rw [← energies.tsum_comm]
    exact energies.prod_symm.prod.hasSum.congr_fun fun n ↦ (finite_row n).tsum_eq.symm
  exact (t.sub (masses.mul_left π)).congr_fun fun n ↦ by rw [decompose]; ring

public lemma variance_nonneg (n : ℕ) : 0 ≤ variation n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public lemma variance_bound (n : ℕ) :
    π * variation n ≤ rate n * (volume.real attracting - 7*π/16) := by
  have h : variation n ≤ density n := by
    rw [decompose]
    exact le_add_of_nonneg_left (by unfold mass; positivity)
  have t := (finite_row n).summable.tsum_le_tsum (fun U ↦ energy_le U n)
    (amounts.mul_right (rate n)).summable
  rw [(finite_row n).tsum_eq,(amounts.mul_right (rate n)).tsum_eq,mul_comm _ (rate n)] at t
  exact (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans t

public theorem variance_tail (N : ℕ) :
    (∑' n, π * variation (n+N)) ≤
      (3/4)*(1/4)^N * (volume.real attracting - 7*π/16) := by
  have d := (hasSum_nat_add_iff' N).mpr variances
  have b := (rate_total.mul_right ((1/4)^N)).mul_right (volume.real attracting - 7*π/16)
  rw [← b.tsum_eq]
  refine d.summable.tsum_le_tsum (fun n ↦ (variance_bound (n+N)).trans_eq ?_) b.summable
  rw [rate,rate,pow_add]
  ring

public theorem area_parts : volume.real attracting =
    7*π/16 + π * (4001/(8*127^3)) + (∑' n, π * variation n) + ∑' U, leftover U := by
  rw [chart_part.tsum_eq,variances.tsum_eq]
  ring

public theorem unweighted_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((7*π/16 + π * (4001/(8*127^3)) + (∑' n, π * variation n) +
        ∑' U, leftover U : ℝ) : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,area_parts]

end Tip

end
end MandelbrotArea.Periods.RadialSum
