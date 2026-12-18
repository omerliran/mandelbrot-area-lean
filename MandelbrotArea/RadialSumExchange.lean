module

public import MandelbrotArea.RadialSumSquare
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
# Exact criterion for absolute rearrangement of all nonlinear orders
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

/-- Squared Wiener norms of the derivative series, omitting the
main cardioid which was included in the explicit constant. -/
@[expose] public def wiener (U : ↑components) :=
  if U = first then 0 else π * (∑' i, ‖modes U i‖)^2

public theorem wiener_eq (U : ↑components) :
    HasSum (fun t ↦ cost t U) (wiener U) := by
  by_cases h : U = first
  · simp [cost,wiener,h]
  have b := (modes_summable U).norm
  have e := (b.hasSum.mul b.hasSum (summable_mul_of_summable_norm b.norm b.norm)).mul_left π
  simpa [cost,wiener,h,pow_two] using e

public lemma raw_iff : Summable raw ↔ Summable wiener := by
  let f : Mode × ↑components → ℝ := fun p ↦ cost p.1 p.2
  have a : Summable f ↔ Summable raw :=
    (summable_prod_of_nonneg (f:=f) (fun p ↦ cost_nonneg p.1 p.2)).trans
      (and_iff_right costs)
  have b : Summable (fun p : ↑components × Mode ↦ f p.swap) ↔ Summable wiener := by
    rw [summable_prod_of_nonneg (f:=fun p : ↑components × Mode ↦ f p.swap)
      (fun p ↦ cost_nonneg p.2 p.1)]
    have e : (fun U : ↑components ↦ ∑' t, f (U,t).swap) = wiener :=
      funext fun U ↦ (wiener_eq U).tsum_eq
    rw [e]
    exact and_iff_right (fun U ↦ (wiener_eq U).summable)
  exact a.symm.trans ((show Summable f ↔ Summable (fun p : ↑components × Mode ↦ f p.swap) from
    ⟨Summable.prod_symm,fun s ↦ s.prod_symm⟩).trans b)

public theorem exchange_iff :
    Summable (fun p : Mode × ↑components ↦ paired p.2 p.1) ↔ Summable wiener := by
  rw [← raw_iff,← variation_iff,← summable_norm_iff,
    summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  exact and_iff_right (fun t ↦ (transmission t).summable.norm)

public theorem exchanged (s : Summable wiener) :
    HasSum (fun t ↦ rateFactor t * covariance t) (∑' U, correction U) := by
  have e := (exchange_iff.mpr s).hasSum
  have b := (Equiv.prodComm _ _).hasSum_iff.mpr e
  have a := b.prod_fiberwise (g:=correction) paired_total
  rw [← a.tsum_eq] at e
  exact e.prod_fiberwise transmission

public theorem unweighted_of_exchange (s : Summable wiener) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((constantPart + fourth/(2*fourth-apery) *
        ∑' t, rateFactor t * covariance t : ℝ) : ℂ) := by
  rw [unweighted,(exchanged s).tsum_eq]

end Affine

end
end MandelbrotArea.Periods.RadialSum
