module

public import MandelbrotArea.FaberGrunskyRow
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
# The concrete matrix for almost every Julia fiber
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
namespace Grunsky
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}
open Mirror
variable {s₀ t₀ : ℕ → ℂ}

public theorem unit (a : AnalyticOnNhd ℂ f (ball 0 1)) (v : f 0 = 1)
    (e : ∀ z ∈ punctured, f z = z*g z) (h : Frame g) (b : volume (Mirror.region g) = 0)
    (p : 0 < d) (q : 0 < m) :
    HasSum (fun j : ℕ ↦ (j:ℂ) * (conj (matrix f d j)*matrix f m j))
      (if m=d then (m:ℂ) else 0) := by
  have k := a _ (mem_ball_self one_pos)
  exact ((row a v e p).full h b (row a v e q)).congr_fun fun j ↦ by
    rw [residual_coeff k,residual_coeff k]

public lemma julia_analytic (h : c ∈ M) : AnalyticOnNhd ℂ (numerator c) (ball 0 1) :=
  fun _ b ↦ Dynamical.analytic (by rw [height,critical_height h]; exact mem_ball_zero_iff.mp b)

public theorem typical_inner : ∀ᵐ θ ∂volume.restrict Harmonic.angles, ∀ d m : ℕ,
    0 < d → 0 < m →
    HasSum (fun j : ℕ ↦ (j:ℂ) *
      (conj (matrix (numerator (Harmonic.land θ)) d j)*matrix (numerator (Harmonic.land θ)) m j))
      (if m=d then (m:ℂ) else 0) := by
  filter_upwards [Harmonic.membership,Pull.typical_null] with θ h t
  obtain ⟨b,e⟩ := fiber h
  rw [← e] at t
  exact fun d m ↦ unit (julia_analytic h) (Dynamical.zero _) (fun _ w ↦ Dynamical.off w.2 _) b t
end Grunsky
end
end MandelbrotArea.Faber
