module

public import MandelbrotArea.TraceTubeIndex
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
# A simultaneous bound for every possible tube center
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

@[expose] public def major (n h : ℕ) (i : Slot h) (c : ℂ) :=
  base n h + tail n h (length h i) (order h i) (cap h i) c

public lemma measurable_major (n h : ℕ) (i : Slot h) :
    Measurable (major n h i) :=
  measurable_const.add (measurable_const.mul
    (Measurable.lintegral_prod_right (measurable_param _)))

/-- A single bound for all choices of the center, before integrating
in parameter. In particular, the center may depend on the depth. -/
public theorem local_bound (u : 0 < h) (s : NoShort c (depth h)) (e : ‖c‖ ≤ 3)
    (l : depth h ≤ n) (z : ℂ) :
    (∫⁻ x in ball z (radius h), param n c x) ≤ ∑ i : Slot h, major n h i c := by
  let D := {x | ‖(quad c)^[n] x‖ ≤ 1}
  have b : MeasurableSet D :=
    measurableSet_le ((joint n).comp (continuous_const.prodMk continuous_id)).norm.measurable
      measurable_const
  have E : D.indicator (param n c) = param n c := by
    ext x
    by_cases p : x ∈ D
    · exact indicator_of_mem p _
    rw [indicator_of_notMem p]
    change ¬ ‖(quad c)^[n] x‖ ≤ 1 at p
    simp [param,diskMass,p]
  have W := lintegral_iUnion_le (μ:=volume) (part c z h) (param n c)
  rw [tsum_fintype] at W
  rw [← E,setLIntegral_indicator b]
  exact (lintegral_mono_set (covered_tube u s e l z)).trans (W.trans
    (Finset.sum_le_sum fun i _ ↦ piece u s e l (shorter h i) z _ _))

public theorem whole (n : ℕ) (b : ℝ) :
    (∫⁻ c, ∫⁻ w in closedBall (0:ℂ) b, param n c w) ≤
      (2:ℝ≥0∞)^n * NNReal.pi * (ENNReal.ofReal b^2 * NNReal.pi) := by
  rw [lintegral_lintegral_swap (measurable_param n).aemeasurable]
  refine (lintegral_mono (fun w ↦ slice n w)).trans ?_
  rw [setLIntegral_const,Complex.volume_closedBall]
end Tube

end
end MandelbrotArea.Periods.Backward
