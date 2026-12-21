module

public import MandelbrotArea.CubicRepelFixed
public import MandelbrotArea.CubicRepelImage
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
# Uniform expansion near the starting visit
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

public lemma derivative_disk (p : 0 < ρ) (t : 1 ≤ T) (e : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ ρ/2 ∧ ∀ {x c : ℂ} {r : ℝ} {f : ℂ → ℂ},
      0 < r → AnalyticOnNhd ℂ f univ →
      (∀ z ∈ ball x (ρ*r^2), dist (f z) c ≤ (2*T)^2*r^2) →
      1+2*ε ≤ ‖deriv f x‖ →
      ∃ M : ℝ, Stretch f x (ν*r^2) (1+ε) M := by
  have W := one_pos.trans_le t
  let ν := min (ρ/2) (ε*ρ^2/(16*(2*T)^2))
  have V : 0 < ν := by unfold ν; positivity
  have P : ν ≤ ρ/2 := min_le_left ..
  have U : 16*(2*T)^2*ν ≤ ε*ρ^2 := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨ν,V,P,?_⟩
  intro x c r f a d h L
  refine ⟨‖deriv f x‖+ε,stretch_of_slope (by positivity) (by linarith)
    (d.mono (subset_univ _)) (show 1+ε+ε ≤ ‖deriv f x‖ by linarith) le_rfl ?_⟩
  intro z b
  have Q : dist z x < ρ*r^2/2 := by
    linarith only [mem_ball.mp b,mul_le_mul_of_nonneg_right P (sq_nonneg r)]
  have D : AnalyticOnNhd ℂ (fun w ↦ f w-c) (ball x (ρ*r^2)) :=
    fun w _ ↦ (d w (mem_univ _)).fun_sub analyticAt_const
  have F := scaled_slope (by positivity : 0 < ρ*r^2) D
    (fun w m ↦ (dist_eq_norm (f w) c).symm.le.trans (h w m)) (mem_ball.mpr Q)
  rw [deriv_sub_const,deriv_sub_const,dist_eq_norm] at F
  refine F.trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (mem_ball.mp b).le (by positivity : 0 ≤ 16*(2*T)^2),
    mul_le_mul_of_nonneg_right U (sq_nonneg r)]
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
