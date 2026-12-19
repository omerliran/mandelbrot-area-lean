module

public import MandelbrotArea.RadialSumLinearPart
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
# A short rational certificate for Apéry's constant
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate

/-- Two alternating tail estimates, written at the reciprocal endpoint. -/
private def lo (y : ℝ) := y^2/2 + y^3/2 + y^4/4 - y^6/12 + y^8/12 - 3*y^10/20
private def hi (y : ℝ) := lo y + 5*y^12/12

private lemma lower (hx : 0 < x) :
    lo x⁻¹ - lo (x+1)⁻¹ ≤ 1 / x^3 := by
  rw [← sub_nonneg]
  unfold lo
  field_simp
  ring_nf
  positivity

private lemma upper (hx : 0 < x) :
    1 / x^3 ≤ hi x⁻¹ - hi (x+1)⁻¹ := by
  rw [← sub_nonneg]
  unfold hi lo
  field_simp
  ring_nf
  positivity

private lemma telescopes (P : ℝ → ℝ) (h : Continuous P) (hz : P 0 = 0) (k : ℕ) :
    Tendsto (fun N : ℕ ↦
      ∑ i ∈ Finset.range N, (P ((i+k:ℕ) : ℝ)⁻¹ - P ((i+1+k:ℕ):ℝ)⁻¹))
      atTop (𝓝 (P (k:ℝ)⁻¹)) := by
  have d := (h.tendsto 0).comp (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)))
  have e := (tendsto_const_nhds (x := P (k:ℝ)⁻¹)).sub d
  simp only [hz,sub_zero] at e
  refine e.congr' (Eventually.of_forall fun N ↦ ?_)
  simpa using (Finset.sum_range_sub' (fun i : ℕ ↦ P ((i+k:ℕ):ℝ)⁻¹) N).symm

private lemma estimates (k : ℕ) (hk : 0 < k) :
    let s := ∑ n ∈ Finset.range k, 1 / (n:ℝ)^3
    lo (k:ℝ)⁻¹ ≤ Affine.apery - s ∧ Affine.apery - s ≤ hi (k:ℝ)⁻¹ := by
  have d := ((hasSum_nat_add_iff' k).mpr Affine.third_value).tendsto_sum_nat
  have l := telescopes lo (by unfold lo; fun_prop) (by simp [lo]) k
  have u := telescopes hi (by unfold hi lo; fun_prop) (by simp [hi,lo]) k
  constructor
  · apply le_of_tendsto_of_tendsto' l d
    intro N
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    simpa [add_right_comm i 1 k] using lower (x:= ((i+k:ℕ):ℝ)) (by positivity)
  · apply le_of_tendsto_of_tendsto' d u
    intro N
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    simpa [add_right_comm i 1 k] using upper (x:= ((i+k:ℕ):ℝ)) (by positivity)

set_option maxRecDepth 4800 in
set_option maxHeartbeats 900000 in
public theorem apery_bounds :
    1.20205690315959428539 < Affine.apery ∧ Affine.apery < 1.20205690315959428540 := by
  have e := estimates 48 (by decide)
  norm_num [hi,lo,Finset.sum_range_succ] at e
  constructor <;> linarith

end Candidate

end
end MandelbrotArea.Periods.RadialSum
