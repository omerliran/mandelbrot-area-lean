module

public import MandelbrotArea.TraceLandingRadial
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

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polar integration of the test against the dynamical rays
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
namespace Shore
open Slice (ann open_ann)
open Distortion (annulus polar_integrable)
open MandelbrotArea.Faber.Harmonic (angles radii near_edge)
variable {θ : ℝ}
open Weak
open Green (expression profile curvature slope_at curvature_at smooth)
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : ℂ → ℂ} {φ ψ : ℂ → ℝ} {e p : ℂ}

open Julia Parapuzzle Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

open MandelbrotArea.Faber (turn)

open Slice (rate rate_nonneg rate_cont tight)
variable {q₁ : ℝ → ℝ} {C D ε : ℝ}

@[expose] public def rectangle (c : ℂ) (φ : ℂ → ℝ) (m : ℕ) (x : ℝ × ℝ) :=
  rate m x.1 * φ (approach c x.2 x.1)

public lemma approach_cont (h : c ∈ M) :
    ContinuousOn (fun x : ℝ × ℝ ↦ approach c x.2 x.1) (Ioo 0 1 ×ˢ angles) := by
  have L : Continuous (fun x : ℝ × ℝ ↦ circleMap 0 x.1 x.2) := by
    simp only [circleMap_zero]
    fun_prop
  intro x e
  have A := spoke e.1.1 e.1.2 x.2
  exact ((external_cont h A.1 A.2).comp
    (f:=fun x : ℝ × ℝ ↦ circleMap 0 x.1 x.2) L.continuousAt).continuousWithinAt

public theorem rectangle_int (h : c ∈ M) (g : Continuous φ) (K : HasCompactSupport φ) (m : ℕ) :
    Integrable (rectangle c φ m) ((volume.restrict (Ioo 0 1)).prod (volume.restrict angles)) := by
  obtain ⟨B,b⟩ := K.exists_bound_of_continuous g
  have : IsFiniteMeasure (volume.restrict angles) := by unfold angles; infer_instance
  have A := (integrable_rate m).comp_fst (volume.restrict angles)
  have U := (g.comp_continuousOn (approach_cont h)).aestronglyMeasurable
    (measurableSet_Ioo.prod measurableSet_Ioo) (μ:=volume.prod volume)
  rw [← Measure.prod_restrict] at U
  exact A.mul_bdd U (Eventually.of_forall fun _ ↦ b _)

public theorem polar (h : c ∈ M) (g : Continuous φ) (K : HasCompactSupport φ) (m : ℕ) :
    (∫ w in ann, Slice.kernel m ‖w‖ * φ (external c w)) =
    ∫ θ in angles, ∫ r in Ioo 0 1, rate m r * φ (approach c θ r) := by
  have A := integral_prod_symm (rectangle c φ m) (rectangle_int h g K m)
  refine Eq.trans ?_ A
  rw [Measure.prod_restrict]
  change (∫ w in annulus (Ioo 0 1), Slice.kernel m ‖w‖ * φ (external c w)) = _
  rw [Distortion.polar_integral measurableSet_Ioo (fun r u ↦ u.1)]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro x v
  rw [Distortion.polar,rectangle,rate,norm_circleMap_zero,abs_of_pos v.1.1,approach,mul_assoc]
end Shore
end Tube

end
end MandelbrotArea.Periods.Backward
