module

public import MandelbrotArea.TraceTubeSheets
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The Jacobian formula on each sheet
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

@[expose] public def jac (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖^2)

public lemma sheet_integral (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (v : InjOn f S) (Y : ℂ → ℝ≥0∞) :
    (∫⁻ z in S, jac (deriv f z) * Y (f z)) = ∫⁻ w in f '' S, Y w := by
  have D (z : ℂ) (_ : z ∈ S) : HasFDerivWithinAt f (fderiv ℝ f z) S z :=
    ((a z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume b D v]
  apply setLIntegral_congr_fun b
  intro z _
  simp only [jac,Complex.fderiv_det (a z).differentiableAt,abs_sq]

public lemma sheet_image (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (v : InjOn f S) : MeasurableSet (f '' S) :=
  measurable_image_of_fderivWithin b
    (fun z _ ↦ ((a z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) v

public theorem sheet_sum (a : ∀ z, AnalyticAt ℂ f z) (b : MeasurableSet S)
    (h : Sheets f S P) :
    (∫⁻ z in S, jac (deriv f z)) = ∑' i, volume (f '' P i) := by
  let g := fun z ↦ jac (deriv f z)
  have E : S.indicator g = (⋃ i, P i).indicator g := by
    ext z
    by_cases m : z ∈ ⋃ i, P i
    · have v : z ∈ S := (iUnion_subset h.sub) m
      rw [indicator_of_mem m,indicator_of_mem v]
    rw [indicator_of_notMem m]
    by_cases v : z ∈ S
    · have e : deriv f z = 0 := by_contra fun e ↦ m (h.cover z v e)
      simp [indicator_of_mem v,g,jac,e]
    exact indicator_of_notMem v _
  change (∫⁻ z in S, g z) = _
  rw [← lintegral_indicator b,E,lintegral_indicator (MeasurableSet.iUnion h.measurable),
    lintegral_iUnion h.measurable h.apart]
  refine tsum_congr fun i ↦ ?_
  simpa [g] using sheet_integral a (h.measurable i) (h.inj i) (fun _ ↦ 1)
end Tube

end
end MandelbrotArea.Periods.Backward
