module

public import MandelbrotArea.CubicRepelControl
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
# A separated expanding fixed point forces expansion at every shorter labeled period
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

public structure Isolated (c x : ℂ) (h : ℕ) (L T ρ ε : ℝ) : Prop where
  lower : L^2/4 ≤ dist x c
  upper : dist x c ≤ T*L^2
  fixed : (quad c)^[h] x = x
  expansion : 1+ε ≤ ‖mulAt c x h‖
  single : ∀ y ∈ ball x (ρ*L^2), (quad c)^[h] y = y → y = x
  avoids : ∀ q, 0 < q → q ≤ h → ∀ y ∈ ball x (ρ*L^2), (quad c)^[q] y ≠ c

/-- Short labeled returns which fix the same point have definite
expansion there, regardless of the level or the two periods. -/
public theorem label_gain (t : 1 ≤ T) (p : 0 < ρ) (e : 0 < ε) (κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x : ℂ} {k h q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → h ≤ k+1 → Isolated c x h L T ρ ε →
      Label c k L κ q → (quad c)^[q] x = x → 1+δ < ‖mulAt c x q‖ := by
  obtain ⟨M,r,F⟩ := NearlyNeutral.multiple t p le_rfl κ
  have A : ∀ᶠ d : ℝ in 𝓝[>] 0, (1+d)^M < 1+ε := by
    have C : Continuous (fun d : ℝ ↦ (1+d)^M) := by fun_prop
    exact C.continuousWithinAt.eventually (gt_mem_nhds (by simpa using e))
  obtain ⟨d,u,w⟩ := ((eventually_mem_nhdsWithin).and A).exists
  refine ⟨d,u,?_⟩
  intro c x k h q L H s v I Q Z
  have y : h ≤ M*q := by
    by_contra! N
    have P := H.pos
    obtain ⟨z,g,Y⟩ := F H s I.lower I.upper Q (N.le.trans v) Z
      (all_repelling s Q.1 Z).le (mem_closedBall_self (by positivity))
    exact I.avoids _ (Nat.mul_pos r Q.1) N.le _ g Y
  by_contra! G
  exact w.not_ge ((I.expansion.trans (common s Z Q.1 I.fixed y)).trans
    (pow_le_pow_left₀ (norm_nonneg _) G _))
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
