module

public import MandelbrotArea.CubicRepelExclusion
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

/-!
# Producing a fixed point from an expanding lag
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Repel

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}
open Gap.Rotor Gap.RigidReturn.Extension Gap.RigidReturn.Sweep.NearlyNeutral
variable {h J₀ : ℕ} {ρ ν : ℝ}

open Gap.RigidReturn.Sweep
variable {M₀ : ℕ}

/-- A uniform lower Lipschitz bound above one makes the
displacement injective. The quarter theorem then gives a fixed point. -/
public theorem fixed (h : Stretch f x r (1+ε) M)
    (u : dist (f x) x < r*ε/4) :
    ∃ z ∈ ball x r, f z = z ∧ ε*dist z x ≤ dist (f x) x ∧
      ∀ y ∈ ball x r, f y = y → y = z := by
  let g := fun y ↦ f y-y
  have p : 0 < ε := by linarith only [h.factor]
  have A : AnalyticOnNhd ℂ g (ball x r) :=
    fun y e ↦ (h.regular _ e).fun_sub analyticAt_id
  have D : InjOn g (ball x r) := by
    intro a v b w e
    have Y := h.growth _ v _ w
    have H : f a - f b = a - b := by
      unfold g at e
      linear_combination e
    rw [dist_eq_norm (f a),H,← dist_eq_norm] at Y
    by_contra C
    exact (lt_mul_of_one_lt_left (dist_pos.mpr C) h.factor).not_ge Y
  have R := h.radius
  have U : ε ≤ ‖deriv g x‖ := by
    unfold g
    rw [deriv_fun_sub (h.regular x (mem_ball_self R)).differentiableAt
      (hasDerivAt_id' x).differentiableAt,deriv_id'']
    have J := norm_sub_norm_le (deriv f x) 1
    rw [norm_one] at J
    linarith only [J,(h.slope _ (mem_ball_self R)).1]
  have Z : (0:ℂ) ∈ ball (g x) (r*‖deriv g x‖/4) := by
    rw [mem_ball,dist_zero_left,show ‖g x‖ = dist (f x) x from (dist_eq_norm ..).symm]
    exact u.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left U R.le) (by norm_num))
  obtain ⟨z,l,E⟩ := koebe_quarter' A D Z
  have F : f z = z := sub_eq_zero.mp E
  refine ⟨z,l,F,?_,fun y v a ↦ D v l ((sub_eq_zero.mpr a).trans E.symm)⟩
  have C := h.growth z l x (mem_ball_self R)
  rw [F] at C
  linarith only [C,dist_triangle z x (f x),dist_comm x (f x)]
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
