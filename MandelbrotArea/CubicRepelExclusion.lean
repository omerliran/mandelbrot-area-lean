module

public import MandelbrotArea.CubicRepelPoint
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
# No weak visit can approach a uniformly isolated repelling point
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

/-- Uniform exclusion of all weak visits from a neighborhood of
any isolated expanding periodic point on this scale. -/
public theorem exclusion (t : 1 ≤ T) (p : 0 < ρ) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c x : ℂ} {k h j : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → h ≤ k+1 → Isolated c x h L T ρ ε →
      j ≤ k+1 → dist (critical j c) x ≤ θ*L^2 → θ < ‖dyn c j‖ := by
  let κ := 1/(32768*(T+1))
  have q : 0 < T := one_pos.trans_le t
  have K : 0 < κ := by unfold κ; positivity
  have W : 32768*κ ≤ 1 := by unfold κ; field_simp; linarith
  have V : 1024*κ*(T+1) ≤ 1 := by unfold κ; field_simp; norm_num
  obtain ⟨δ,u,G⟩ := label_gain t p e κ
  have A (α : ℝ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (0 < α → d ≤ α/32 ∧ (9+8*(T+1))*d < ρ ∧ d ≤ δ/2 ∧ 544*d ≤ α*(δ/2)) := by
    by_cases l : 0 < α
    · obtain ⟨d,a,b,E⟩ := tolerance t p l u
      exact ⟨d,a,b,fun _ ↦ E⟩
    exact ⟨1,one_pos,le_rfl,fun f ↦ (l f).elim⟩
  choose d a b D using A
  obtain ⟨θ,Z,_,F⟩ := NearlyNeutral.balanced t K W V (e:=d) (fun α _ _ ↦ ⟨a α,b α⟩)
  refine ⟨θ,Z,?_⟩
  intro c x k h j L H s v I l r
  by_contra! z
  obtain ⟨α,m,_,i,_,n,Y,X⟩ := F H s l (show AtPoint c x j L θ from ⟨z,r⟩) I.upper
  obtain ⟨B,C,P,S⟩ := D α m
  obtain ⟨Q,R⟩ := same_point s H I m (a α) (b α) B C P S Y X
  exact (G H s v I Y.label Q).not_ge R
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
