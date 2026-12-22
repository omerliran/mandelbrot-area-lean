module

public import MandelbrotArea.ParameterWindowDisks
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A finite area budget through each horizon
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

public lemma point (n : ℕ) (x : ℂ) :
    ∑ H ∈ family n, (disk n H).indicator (1 : ℂ → ℝ≥0∞) x ≤
      ((3*n+2:ℕ):ℝ≥0∞)*(ball (0:ℂ) 3).indicator 1 x := by
  by_cases h : x ∈ ball (0:ℂ) 3
  · rw [indicator_of_mem h,Pi.one_apply,mul_one]
    simp only [Set.indicator,Pi.one_apply,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    exact_mod_cast overlap n x
  rw [indicator_of_notMem h,mul_zero]
  exact le_of_eq (Finset.sum_eq_zero fun H _ ↦ indicator_of_notMem (fun g ↦ h (contained n H g)) _)

public theorem budget (n : ℕ) :
    ∑ H ∈ family n, volume (disk n H) ≤
      ((3*n+2:ℕ):ℝ≥0∞)*volume (ball (0:ℂ) 3) := by
  let v (H : ↑components) := (disk n H).indicator (1 : ℂ → ℝ≥0∞)
  have e : ∀ H, MeasurableSet (disk n H) := fun _ ↦ measurableSet_ball
  have t := lintegral_mono (μ:=volume) (point n)
  rw [lintegral_finsetSum (f:=v) _ (fun H _ ↦ measurable_const.indicator (e H)),
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),lintegral_indicator_one measurableSet_ball] at t
  simp only [v,lintegral_indicator_one (e _)] at t
  exact t
end Window
end
end MandelbrotArea.Periods
