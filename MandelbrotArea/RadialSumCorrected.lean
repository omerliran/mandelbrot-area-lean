module

public import MandelbrotArea.RadialSumCubicDefect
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
/-!
# Removing the first nonzero correction exactly
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

@[expose] public def balance (p : ℕ) := ∑ U ∈ Collar.block p, correction U

public theorem balance_total : HasSum balance (∑' U, correction U) := by
  refine (correction_total.summable.hasSum.tsum_fiberwise period).congr_fun fun p ↦ ?_
  rw [tsum_subtype,tsum_eq_sum (s:=Collar.block p)]
  · refine Finset.sum_congr rfl fun U h ↦ ?_
    rw [indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp h)]
  · exact fun U h ↦ indicator_of_notMem
      (show U ∉ period ⁻¹' {p} from mt Collar.mem_block.mpr h) _

public lemma balance_zero : balance 0 = 0 := by
  exact Finset.sum_eq_zero fun U h ↦
    ((period_pos U).ne' (Collar.mem_block.mp h)).elim

public lemma balance_one : balance 1 = 0 := by
  apply Finset.sum_eq_zero
  intro U h
  rw [correction,ite_eq_left (only_first.mp (Collar.mem_block.mp h))]

public theorem balance_later : HasSum (fun n ↦ balance (n+4))
    ((∑' U, correction U) - (Three.third-π/54)) := by
  have e := (hasSum_nat_add_iff' 4).mpr balance_total
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_one,balance_zero,balance_one,show balance 2 = 0 from two_correction,
    show balance 3 = _ from three_correction,zero_add,zero_add,zero_add] at e
  exact e

@[expose] public def corrected :=
  constantPart + fourth/(2*fourth-apery) * (Three.third-π/54)

public theorem corrected_lt : corrected < constantPart := by
  have p : 0 < fourth/(2*fourth-apery) := div_pos positive denominator
  have e := cubic_defect
  rw [three_correction] at e
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg p (by linarith [Real.pi_pos]))

public theorem corrected_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((corrected + fourth/(2*fourth-apery) *
        (∑' n : ℕ, balance (n+4)) : ℝ) : ℂ) := by
  rw [unweighted,balance_later.tsum_eq,corrected]
  congr 2
  ring

end Affine

end
end MandelbrotArea.Periods.RadialSum
