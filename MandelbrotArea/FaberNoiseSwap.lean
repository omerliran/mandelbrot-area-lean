module

public import MandelbrotArea.FaberNoiseKernel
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# Two-circle integration with continuous data
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

variable {D : ℂ → ℂ → ℝ}

@[expose] public def panel (D : ℂ → ℂ → ℝ) (s R : ℝ) (t u : ℝ) :=
  D (circleMap 0 s t) (circleMap 0 R u)

public lemma panel_integrable (p : 0 ≤ s) (q : 0 ≤ R)
    (h : ContinuousOn (uncurry D) (sphere 0 s ×ˢ sphere 0 R)) :
    Integrable (uncurry (panel D s R)) (Return.μ.prod Return.μ) := by
  have a : Continuous (uncurry (panel D s R)) :=
    h.comp_continuous (((continuous_circleMap 0 s).comp continuous_fst).prodMk
      ((continuous_circleMap 0 R).comp continuous_snd))
      (fun t ↦ ⟨circleMap_mem_sphere _ p _,circleMap_mem_sphere _ q _⟩)
  rw [Return.μ,Measure.prod_restrict]
  apply IntegrableOn.mono_set (a.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc))
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

public lemma panel_mean (D : ℂ → ℂ → ℝ) (s R : ℝ) :
    (∫ t, ∫ u, panel D s R t u ∂Return.μ ∂Return.μ) =
      (2*π)*(2*π)*circleAverage (fun w ↦ circleAverage (D w) 0 R) 0 s := by
  unfold panel Return.μ
  simp_rw [arc_average (D _)]
  rw [integral_const_mul,arc_average (fun w ↦ circleAverage (D w) 0 R),mul_assoc (2*π) (2*π)]

public theorem swap (p : 0 ≤ s) (q : 0 ≤ R)
    (h : ContinuousOn (uncurry D) (sphere 0 s ×ˢ sphere 0 R)) :
    circleAverage (fun w ↦ circleAverage (D w) 0 R) 0 s =
      circleAverage (fun z ↦ circleAverage (fun w ↦ D w z) 0 s) 0 R := by
  apply mul_left_cancel₀ (show (2*π)*(2*π) ≠ 0 by positivity)
  rw [← panel_mean D,← panel_mean (fun z w ↦ D w z)]
  exact integral_integral_swap (panel_integrable p q h)

public lemma panel_slice (p : 0 ≤ s) (q : 0 ≤ R)
    (h : ContinuousOn (uncurry D) (sphere 0 s ×ˢ sphere 0 R)) :
    CircleIntegrable (fun w ↦ circleAverage (D w) 0 R) 0 s := by
  have a := (panel_integrable p q h).integral_prod_left.const_mul (2*π)⁻¹
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  simp only [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le
    (by positivity : (0:ℝ) ≤ 2*π)]
  exact a
end Noise
end
end MandelbrotArea.Faber
