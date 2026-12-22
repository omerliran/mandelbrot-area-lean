module

public import MandelbrotArea.FaberHardyPartial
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

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Radial boundary values and a uniform majorant on the outer annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Hardy
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {p : ℝ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

@[expose] public def edge (P : ℂ → ℂ) (d : ℕ) (θ : ℝ) :=
  circleMap 0 1 θ ^ d * P (land θ)

public theorem edge_limit (a : Expansion P B d) :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (fun r ↦ B (circleMap 0 r θ))
      (𝓝[<] 1) (𝓝 (edge P d θ)) := by
  filter_upwards [landing] with θ h
  have t : Tendsto (fun r : ℝ ↦ circleMap 0 r θ) (𝓝[<] 1) (𝓝 (circleMap 0 1 θ)) := by
    simp only [circleMap_zero]
    exact (tendsto_nhdsWithin_of_tendsto_nhds
      ((Complex.continuous_ofReal.mul continuous_const).tendsto _))
  have v := (a.entire _).continuousAt.tendsto.comp h
  exact ((t.pow d).mul v).congr' (Dynamical.radii.mono fun r e ↦
    (a.relates _ (spoke e.1 e.2 θ)).symm)

public lemma continuous_circle (a : Expansion P B d) (h : 0 < R) (e : R < 1) :
    Continuous (fun θ ↦ B (circleMap 0 R θ)) :=
  continuous_iff_continuousAt.mpr fun θ ↦
    (a.regular _ (spoke h e θ).1).continuousAt.comp (continuous_circleMap _ _).continuousAt

public lemma edge_bounded (a : Expansion P B d) :
    ∃ K : ℝ, ∀ r : ℝ, 1/2 < r → r < 1 → ∀ θ : ℝ, ‖B (circleMap 0 r θ)‖ ≤ K := by
  have t : Continuous P := continuous_iff_continuousAt.mpr fun z ↦ (a.entire z).continuousAt
  obtain ⟨K,k⟩ := (isCompact_closedBall (0:ℂ) 8).exists_bound_of_continuousOn t.continuousOn
  refine ⟨K,fun r p q θ ↦ ?_⟩
  have l : 0 < r := by linarith
  have y := spoke l q θ
  have h := exterior_bound y (by rw [norm_circleMap_zero,abs_of_pos l]; exact p.le)
  rw [a.relates _ y,norm_mul,norm_pow,norm_circleMap_zero,abs_of_pos l]
  exact (mul_le_of_le_one_left (_root_.norm_nonneg _) (pow_le_one₀ l.le q.le)).trans
    (k _ (mem_closedBall_zero_iff.mpr h))
end Hardy
end
end MandelbrotArea.Faber
