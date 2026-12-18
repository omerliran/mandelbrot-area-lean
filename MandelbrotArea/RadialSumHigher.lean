module

public import MandelbrotArea.RadialSumTransmission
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
# The remainder after summing any finite collection of Taylor interactions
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

@[expose] public def selected (F : Finset Mode) :=
  ∑ t ∈ F, rateFactor t * covariance t

@[expose] public def remainder (F : Finset Mode) (U : ↑components) :=
  ∑' t : ↑((↑F : Set Mode)ᶜ), paired U t.val

public theorem remainder_total (F : Finset Mode) :
    HasSum (remainder F) ((∑' U, correction U)-selected F) := by
  have e : HasSum (fun U ↦ ∑ t ∈ F, paired U t) (selected F) :=
    hasSum_sum fun t _ ↦ transmission t
  refine (correction_total.summable.hasSum.sub e).congr_fun fun U ↦ ?_
  have h := (paired_total U).summable.sum_add_tsum_compl (s:=F)
  rw [(paired_total U).tsum_eq,add_comm] at h
  exact eq_sub_of_add_eq h

public theorem separated (F : Finset Mode) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((constantPart + fourth/(2*fourth-apery) *
        (selected F + ∑' U, remainder F U) : ℝ) : ℂ) := by
  rw [unweighted,(remainder_total F).tsum_eq,add_sub_cancel]

public theorem covariance_swap (i j : ℕ) : covariance (i,j) = covariance (j,i) := by
  refine tsum_congr fun U ↦ ?_
  have t (z w : ℂ) : (z * conj w).re = (w * conj z).re := by
    simp only [Complex.mul_re,Complex.conj_im,Complex.conj_re]
    ring
  simp only [entry,product,t (modes U i) (modes U j)]

@[expose] public def throughTwo : Finset Mode := {(0,0),(0,1),(1,0),(1,1)}

public theorem quadratic_formula :
    selected throughTwo =
      -(1-factor)/2 * covariance (1,1) - 2*(2-1/fourth)*covariance (0,1) := by
  have a : rateFactor (0,1) = 1/fourth-2 := by
    rw [rate_off (by decide)]
    norm_num [divisorSum]
  have b : rateFactor (1,0) = 1/fourth-2 := by
    rw [rate_off (by decide)]
    norm_num [divisorSum]
  rw [selected,throughTwo,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton,rate_zero,a,b,covariance_swap 1 0,
    rate_diagonal]
  push_cast
  ring

public theorem through_quadratic :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((constantPart - covariance (1,1)/2 -
        2*(2*fourth-1)/(2*fourth-apery)*covariance (0,1) +
        fourth/(2*fourth-apery) * ∑' U, remainder throughTwo U : ℝ) : ℂ) := by
  rw [separated throughTwo,quadratic_formula]
  congr 2
  have h := positive
  have p := denominator
  rw [factor]
  field_simp
  linear_combination -(covariance (1,1))*(mul_inv_cancel₀ p.ne')

end Affine

end
end MandelbrotArea.Periods.RadialSum
