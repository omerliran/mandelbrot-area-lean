module

public import MandelbrotArea.TraceCompareTotal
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A common comparison on all measurable subsets of the open tests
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
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

public lemma sequence_apply (e : P) (n : ℕ) (b : MeasurableSet K) :
    Directional.sequence e n K =
      ∫⁻ p in K ∩ box, ENNReal.ofReal (portion e n p) := by
  rw [Directional.sequence,Measure.restrict_apply b,
    withDensity_apply _ (b.inter compact_box.measurableSet)]

/-- This comparison holds simultaneously for all measurable subsets
of the open tests at every large enough approximation depth. -/
public theorem finite (u : 0 < h) (l : 2*depth h ≤ n)
    (b : MeasurableSet K) (v : K ⊆ Wide.domain ∩ Gate h) :
    (component unit_coord n : Measure P) K ≤
      ENNReal.ofReal (rate h) * (component unit_fiber n : Measure P) K + small h := by
  change Directional.sequence (1,0) n K ≤
    ENNReal.ofReal (rate h) * Directional.sequence (0,1) n K + small h
  rw [sequence_apply _ _ b,sequence_apply _ _ b]
  have D := lintegral_mono (μ:=volume.restrict (K ∩ box)) (separate n h)
  have A := (continuous_portion (0,1) n).measurable.ennreal_ofReal
  have A' : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (rate h) *
      ENNReal.ofReal (portion (0,1) n p)) := measurable_const.mul A
  rw [lintegral_add_left A',lintegral_const_mul _ A] at D
  exact D.trans (add_le_add le_rfl ((lintegral_mono_set
    (inter_subset_left.trans v)).trans (integral_bound u l)))
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
