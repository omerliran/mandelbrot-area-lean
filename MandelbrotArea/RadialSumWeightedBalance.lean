module

public import MandelbrotArea.RadialSumWeightedPrimitive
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
# The exact area identity for a bounded nonnegative multiplicative weight
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
@[expose] public def row (χ : ℕ → ℝ) (f : ↑components → ℝ) (U : ↑components) :=
  χ (period U)*f U

@[expose] public def amount (χ : ℕ → ℝ) := ∑' U, row χ rest U
@[expose] public def defect (χ : ℕ → ℝ) := (1-cost χ)*amount χ - π*slopeCost χ

public lemma rest_ge (U : ↑components) : 0 ≤ rest U := by
  unfold rest
  split
  · exact le_rfl
  · exact measureReal_nonneg

public theorem amount_sum (h : Admissible χ) :
    HasSum (row χ rest) (amount χ) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun U ↦ mul_nonneg (h.nonneg _) (rest_ge U)) ?_
    rest_total.summable
  exact fun U ↦ mul_le_of_le_one_left (rest_ge U) (h.bound _)

private lemma cross {f : ↑components → ℝ} {g : Turn → ℝ}
    (a : HasSum f x) (b : HasSum g y) : HasSum (fun e : Edge ↦ f e.1 * g e.2) (x*y) :=
  a.mul b (summable_mul_of_summable_norm a.summable.norm b.summable.norm)

public theorem transmission (h : Admissible χ) :
    HasSum (row χ inherited) (amount χ * cost χ + π*slopeCost χ) := by
  have B := cross (amount_sum h) (contacts h)
  have F := cross (hasSum_ite_eq first (1:ℝ)) ((slopes h).mul_left π)
  rw [one_mul] at F
  apply (Affine.distinct.hasSum_iff ?_).mp
  · refine (B.add F).congr_fun ?_
    rintro ⟨U,w⟩
    obtain ⟨_,k⟩ := Affine.contact U w
    have j : 0 < orderOf w.val := one_pos.trans w.property
    rw [Function.comp_apply,row,k.periods,h.mul _ _ (period_pos U) j,inherited_edge]
    by_cases u : U = first
    · subst U
      simp [row,rest,along,rotation,transport,first_linear,first_period,h.one]
      ring
    simp [row,rest,along,rotation,u]
    ring
  · intro U e
    simp only [row,inherited_zero e,mul_zero]

public theorem corrections (h : Admissible χ) :
    HasSum (row χ Affine.correction) (defect χ) := by
  rw [defect,sub_mul,one_mul,mul_comm (cost χ),sub_sub]
  refine ((amount_sum h).sub (transmission h)).congr_fun fun U ↦ ?_
  rw [row,correction_eq,mul_sub,row,row]

public theorem balances (h : Admissible χ) :
    HasSum (fun n ↦ χ n * Affine.balance n) (defect χ) := by
  refine ((corrections h).tsum_fiberwise period).congr_fun fun p ↦ ?_
  rw [tsum_subtype,tsum_eq_sum (s:=Collar.block p)]
  · rw [Affine.balance,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U e
    rw [indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp e),
      row,Collar.mem_block.mp e]
  exact fun U e ↦ indicator_of_notMem (show U ∉ period ⁻¹' {p} from mt Collar.mem_block.mpr e) _

end Weighted

end
end MandelbrotArea.Periods.RadialSum
