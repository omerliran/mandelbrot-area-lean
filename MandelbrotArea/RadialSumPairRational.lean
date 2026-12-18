module

public import MandelbrotArea.RadialSumPairTangent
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
# The unweighted area as a limit of rational quotients of holomorphic moments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

public lemma secant_limit :
    Tendsto (fun t : ℝ ↦ (Real.exp t - 1)/t) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [zero_add,Real.exp_zero,smul_eq_mul,← div_eq_inv_mul] using
    (Real.hasDerivAt_exp 0).tendsto_slope_zero

public lemma growth_next : Tendsto (fun j ↦ growth (j+1)) atTop (𝓝 exponent) :=
  rate.comp (tendsto_add_atTop_nat 1)

public theorem slopes : Tendsto productSlope atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun r h ↦ ?_,fun r h ↦ ?_⟩
  · have v := secant_limit.mono_left (nhdsLT_le_nhdsNE (0:ℝ))
    obtain ⟨t,e,p⟩ := ((v.eventually_const_lt h).and
      (show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin)).exists
    have b := (lt_div_iff_of_neg p).mp e
    have u : Real.exp t + volume.real attracting / π - t*r < exponent := by
      unfold exponent
      linarith
    filter_upwards [growth_next.eventually_const_lt u] with j d
    by_contra! l
    linarith [mul_le_mul_of_nonpos_left l p.le,tangent_line j t]
  · have v := secant_limit.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
    obtain ⟨t,e,p⟩ := ((v.eventually_lt_const h).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
    have b := (div_lt_iff₀ p).mp e
    have u : Real.exp t + volume.real attracting / π - t*r < exponent := by
      unfold exponent
      linarith
    filter_upwards [growth_next.eventually_const_lt u] with j d
    by_contra! l
    linarith [mul_le_mul_of_nonneg_left l p.le,tangent_line j t]

@[expose] public def quotient (j : ℕ) : ℚ := joint (j+1) (j+1) / joint (j+1) j - 1

public lemma quotient_eq (j : ℕ) :
    (quotient j:ℝ) = growth (j+1)/productSlope j - 1 := by
  have b : 0 < growth (j+1) := Real.rpow_pos_of_pos (diagonal_pos _) _
  rw [quotient,productSlope,rationalSlope,slope]
  push_cast
  have d : (joint (j+1) (j+1):ℝ) ≠ 0 := by exact_mod_cast (joint_pos (j+1) (j+1)).ne'
  have e : (joint (j+1) j:ℝ) ≠ 0 := by exact_mod_cast (joint_pos (j+1) j).ne'
  field_simp

public theorem area_quotient :
    Tendsto (fun j ↦ (quotient j:ℝ)) atTop (𝓝 (volume.real attracting / π)) := by
  have h := (growth_next.div slopes one_ne_zero).sub_const 1
  simp only [Pi.div_apply,div_one,exponent,add_sub_cancel_left] at h
  exact h.congr' (Eventually.of_forall fun j ↦ (quotient_eq j).symm)

public theorem radial_quotient :
    Tendsto (fun j ↦ -2*(π:ℂ)*(quotient j:ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp area_quotient).const_mul
    (-2*(π:ℂ))
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  convert h using 1
  · simp
  congr 1
  push_cast
  field_simp

end TracePair

end
end MandelbrotArea.Periods.RadialSum
