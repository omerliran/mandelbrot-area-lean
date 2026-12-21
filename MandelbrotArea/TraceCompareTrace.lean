module

public import MandelbrotArea.TraceCompareRegular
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

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Comparison on arbitrary subsets of the trace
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

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

public abbrev horiz (V : Family) : Measure P := V Directional.coord unit_coord
public abbrev vert (V : Family) : Measure P := V fiber unit_fiber

/-- The error and the coefficient are independent of the set, the
limiting filter and the chosen system of directional measures. -/
public theorem trace : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space} {V : Family}, System μ V →
    ∀ {K : Set P}, K ⊆ Wide.domain →
      horiz V K ≤ ENNReal.ofReal (rate h) * vert V K + small h := by
  filter_upwards [Fiber.full,eventually_gt_atTop 0] with h g u
  intro μ V H K k
  have a : K ≤ᵐ[horiz V] K ∩ Gate h := by
    apply ae_mono (H.repr Directional.coord unit_coord).dominated
    filter_upwards [g H.trace] with x b e using
      ⟨e,b (mem_ball_zero_iff.mp (k e)).le⟩
  obtain ⟨L,l,d,_,W⟩ := H.joint
  apply le_trans (measure_mono_ae a)
  refine le_trans (compare_limit (B:=small h) (C:=ENNReal.ofReal (rate h))
    (Wide.domain_open.inter (gate_open h)) (inter_subset_inter k (Subset.refl (Gate h)))
    (W Directional.coord unit_coord) (W fiber unit_fiber) ?_ ENNReal.ofReal_ne_top) ?_
  · filter_upwards [(eventually_ge_atTop (2*depth h)).filter_mono d] with n y
    intro S v o
    exact finite u y o.measurableSet v
  exact add_le_add (mul_le_mul_right (measure_mono (μ:=vert V) inter_subset_left) _) le_rfl
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
