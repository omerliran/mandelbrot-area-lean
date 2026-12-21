module

public import MandelbrotArea.TraceLandingFrontier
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
# An integral estimate split at an inner radius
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

public lemma integrable_rate (m : ℕ) : IntegrableOn (rate m) (Ioo 0 1) :=
  (rate_cont m).integrableOn_Icc.mono_set Ioo_subset_Icc_self

public lemma radial_bound (hm : 0 < m) (b : ∀ r, ‖q₁ r‖ ≤ C) :
    ‖∫ r in Ioo 0 1, rate m r * q₁ r‖ ≤ C := by
  have A := (integrable_rate m).mul_const C
  have B : (∫ r in Ioo 0 1, rate m r * C) = C := by
    rw [integral_mul_const,Slice.unit hm,one_mul]
  refine (norm_integral_le_of_norm_le A ?_).trans_eq B
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r u
  have L := rate_nonneg m u.1.le
  rw [norm_mul,Real.norm_of_nonneg L]
  exact mul_le_mul_of_nonneg_left (b r) L

public theorem error (hm : 0 < m) (hn : 0 ≤ ε) (q : t < 1)
    (b : ∀ r, ‖q₁ r‖ ≤ C) (d : ∀ r ∈ Ioo t 1, ‖q₁ r‖ ≤ ε) :
    ‖∫ r in Ioo 0 1, rate m r * q₁ r‖ ≤ ε + (∫ r in Ioo 0 t, rate m r) * C := by
  have A := integrable_rate m
  have B := (A.mul_const ε).add ((A.mul_const C).indicator (measurableSet_Ioc (a:=0) (b:=t)))
  refine (norm_integral_le_of_norm_le B ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo]
      with r u
    have L := rate_nonneg m u.1.le
    rw [norm_mul,Real.norm_of_nonneg L]
    simp only [Pi.add_apply]
    rcases le_or_gt r t with v|v
    · rw [indicator_of_mem (show r ∈ Ioc 0 t from ⟨u.1,v⟩)]
      exact le_add_of_nonneg_of_le (mul_nonneg L hn) (mul_le_mul_of_nonneg_left (b r) L)
    rw [indicator_of_notMem (show r ∉ Ioc 0 t from fun x ↦ v.not_ge x.2),add_zero]
    exact mul_le_mul_of_nonneg_left (d r ⟨v,u.2⟩) L
  simp only [Pi.add_apply]
  rw [integral_add (A.mul_const ε) ((A.mul_const C).indicator measurableSet_Ioc),
    integral_mul_const,Slice.unit hm,one_mul,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc 0 t ⊆ Ioo 0 1 from
      fun _ u ↦ ⟨u.1,u.2.trans_lt q⟩),integral_mul_const,setIntegral_congr_set Ioo_ae_eq_Ioc]
end Shore
end Tube

end
end MandelbrotArea.Periods.Backward
