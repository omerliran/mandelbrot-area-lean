module

public import MandelbrotArea.RimReturnPlaneFlightClearance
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

/-!
# Exclusion of flat iterates by a compact connected enclosure
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
variable {Z : Set ℂ}

/-- A single continuum avoiding the limiting orbit suffices at this location and
scale. Its diameter and its clearance may depend on both. -/
public theorem flat_exclusion (L : Ultrafilter ι) (s : InfiniteReturns c)
    (p : 0 < d) (w : d ≤ ‖o‖)
    (a : U ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ)
    (k : IsCompact U) (g : IsPreconnected U) (f : (0:ℂ) ∈ solid U)
    (m : y ∈ U) (e : dist o y < d/1000000000) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in (L:Filter ι), ∀ n : ℕ, 0 < n →
      ¬WideFlat.DiskAt c (critical (κ₀ i) c*o) n (d/‖o‖*‖critical (κ₀ i) c*o‖) η := by
  obtain ⟨δ,j,G⟩ := clear_compact L k a
  obtain ⟨T,J⟩ := k.isBounded.subset_closedBall y
  let α := min (1/1024) (min (δ/2048) (d/4000000000))
  have q : 0 < α := by unfold α; positivity
  have A : 1024*α ≤ 1 := by linarith only [show α ≤ 1/1024 from min_le_left _ _]
  have D : 4*α ≤ d/1000000000 := by
    linarith only [show α ≤ d/4000000000 from (min_le_right _ _).trans (min_le_right _ _)]
  have P : 2048*α ≤ δ := by
    linarith only [show α ≤ δ/2048 from (min_le_right _ _).trans (min_le_left _ _)]
  obtain ⟨θ,l,F⟩ := hull T q A D
  refine ⟨θ/d,by positivity,?_⟩
  filter_upwards [G] with i H n n₀ X
  let v := critical (κ₀ i) c
  have r : 0 < ‖v‖ := norm_pos_iff.mpr (s.no_center _)
  have d₁ : Differentiable ℂ (fun z ↦ v*z) := (differentiable_const v).mul differentiable_id
  refine F (Real.sqrt_pos_of_pos r) n₀ (move_disk p r w e X)
    (g.image _ d₁.continuous.continuousOn) (mem_image_of_mem _ m) ?_ ?_ ?_
  · rintro _ ⟨z,b,rfl⟩
    rw [mem_closedBall,Real.sq_sqrt r.le,dilate_dist]
    exact mul_le_mul_of_nonneg_right (mem_closedBall.mp (J b)) r.le
  · rintro _ ⟨z,b,rfl⟩ _
    exact scale_clear (s.no_center _) (H z b) P
  simpa using Envelope.image d₁ (mapsTo_image (fun z ↦ v*z) U) f

/-- All flight durations can be compared, with no common circular gaps. -/
public theorem separate_outside (L : Ultrafilter ι) (s : InfiniteReturns c)
    (t : IsTotallyDisconnected (postLimit (L:Filter ι) c κ₀)) :
    ∃ eligible : ℂ → ℝ → ℕ → Prop, Separated c eligible (fun _ _ ↦ True) ∧
      ∀ d : ℝ, 0 < d → ∀ o : ℂ, d ≤ ‖o‖ → ∀ᶠ i in (L:Filter ι), eligible o d (κ₀ i) := by
  have E (d : ℝ) (p : 0 < d) (o : ℂ) (w : d ≤ ‖o‖) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in (L:Filter ι), ∀ n : ℕ, 0 < n →
      ¬WideFlat.DiskAt c (critical (κ₀ i) c*o) n (d/‖o‖*‖critical (κ₀ i) c*o‖) η := by
    obtain ⟨U,a,k,g,f,y,m,e⟩ := encircle post_closed t o
      (show 0 < d/1000000000 by positivity)
    exact flat_exclusion L s p w a k g f m e
  choose η j H using E
  let Q := fun (o : ℂ) (d : ℝ) (k : ℕ) ↦ ∀ (p : 0 < d) (w : d ≤ ‖o‖), ∀ n : ℕ,
    0 < n → ¬WideFlat.DiskAt c (critical k c*o) n (d/‖o‖*‖critical k c*o‖) (η d p o w)
  refine ⟨Q,unlimited s ?_,?_⟩
  · intro d o p w
    exact ⟨_,j d p o w,fun u b ↦ u p w _ b⟩
  intro d p o w
  exact (H d p o w).mono fun _ h _ _ ↦ h

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
