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
# A uniform disk for the phase map even at the final time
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

public theorem image (Ω : Source c k r R A B δ) (u : i < j) (v : j ≤ k)
    (p : ‖critical j c‖ ≤ T*r) (w : 64*ρ*A ≤ ‖dyn c (i+1)‖)
    (b : x ∈ ball (critical (i+1) c) (ρ*r^2)) :
    dist ((quad c)^[j-i] x) c ≤ (2*T)^2 * r^2 := by
  have H := Ω.clear.pos
  have l : i+1 ≤ k := u.trans_le v
  have X : x ∈ ball ((quad c)^[i+1] c) (R/16*‖deriv ((quad c)^[i+1]) c‖/4) := by
    rw [mem_ball,← critical_eq,(state _ _ _).2.deriv]
    apply (mem_ball.mp b).trans_le
    change ρ*r^2 ≤ R/16*‖dyn c (i+1)‖/4
    rw [← Ω.scale]
    linarith only [mul_le_mul_of_nonneg_right w H.le]
  obtain ⟨y,m,rfl⟩ := koebe_quarter' ((iterate_entire c _).mono (subset_univ _))
    ((Ω.injective l).mono (ball_subset_ball (show R/16 ≤ R by linarith))) X
  have G := (physical_growth ((iterate_entire c _).mono (subset_univ _)) (Ω.injective v)
    (z:=y) (by linarith only [mem_ball.mp m,H])).1
  rw [← critical_eq,(state _ _ _).2.deriv] at G
  change dist ((quad c)^[j] y) (critical j c) ≤ 2*dist y c*‖dyn c j‖ at G
  have D : ‖(quad c)^[j] y‖ ≤ 2*T*r := by
    rw [dist_eq_norm] at G
    linarith only [G,p,norm_nonneg (critical j c),norm_sub_norm_le ((quad c)^[j] y) (critical j c),Ω.clear.slope v,
      mul_le_mul_of_nonneg_right (mem_ball.mp m).le (norm_nonneg (dyn c j))]
  rw [← iterate_add_apply,show j-i+(i+1)=j+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) D _
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
