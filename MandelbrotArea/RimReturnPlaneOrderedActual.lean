module

public import MandelbrotArea.RimReturnPlaneOrderedTransfer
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
# Counting only actual critical visits after the last close return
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}

/-- Visits to a fixed disk along the critical orbit since the most
recent entrance into the central hole, grouped by derivative. -/
@[expose] public def actual (c u o : ℂ) (R α : ℝ) (j : ℕ) :=
  (Finset.range j).filter fun i ↦ critical i c ∈ closedBall (u*o) (‖u‖*R) ∧
    ‖dyn c j‖/8 < ‖dyn c i‖ ∧ ‖dyn c i‖ < 48*‖dyn c j‖ ∧
    ∀ l, i ≤ l → l < j → α*‖u‖ ≤ ‖critical l c‖

/-- No nearby orbit is needed to read the obstruction. The reference
derivative and every marked derivative are on the actual critical orbit. -/
public theorem many.actual_count (s : InfiniteReturns c) (v : u ≠ 0)
    (h : many c u o R α (N+1)) :
    ∃ j : ℕ, critical j c ∈ closedBall (u*o) (‖u‖*(2*R)) ∧
      N < (actual c u o (2*R) (α/2) j).card := by
  obtain ⟨z,y,n,r,p,t,_,a,_,_,d,b,H⟩ := h
  have h₀ := mul_pos (norm_pos_iff.mpr v) p
  have h₁ := mul_le_mul_of_nonneg_left t (norm_nonneg u)
  obtain ⟨j,m,q,I,b₀,l,W⟩ := H.stop h₀ b
  refine ⟨j,mem_closedBall.mpr ?_,?_⟩
  · linarith only [h₀,h₁,mem_ball.mp q,mem_closedBall.mp a,dist_triangle (critical j c) y (u*o)]
  have M (i) (e : i ∈ I) : i < n := Finset.mem_range.mp (Finset.mem_filter.mp (b₀ e)).1
  suffices I.card ≤ (actual c u o (2*R) (α/2) j).card by omega
  refine Finset.card_le_card_of_injOn (fun i ↦ j-(n-i)) ?_ ?_
  · intro i f
    obtain ⟨g₀,h₂,g,L,V,E⟩ := W i f
    have K := suffix_avoid (M i f) d
    have Y := (Finset.mem_filter.mp (b₀ f)).2.2
    rw [← V] at h₂ K Y
    obtain ⟨d₀,e⟩ := transfer_visit s h₀ L q g₀ E Y h₂ K
    have : i < n := M i f
    change j-(n-i) ∈ actual c u o (2*R) (α/2) j
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt (by omega) (Nat.sub_pos_of_lt this)),mem_closedBall.mpr (by
      linarith only [h₀,h₁,d₀,mem_closedBall.mp a,dist_triangle (critical (j-(n-i)) c) y (u*o)]),e⟩
  intro i e j₀ f r
  change j-(n-i) = j-(n-j₀) at r
  have a₁ := M i e
  have a₂ := M j₀ f
  have a₃ := (W i e).1
  have a₄ := (W j₀ f).1
  clear * - a₁ a₂ a₃ a₄ r
  omega

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
