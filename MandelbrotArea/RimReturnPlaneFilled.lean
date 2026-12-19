module

public import MandelbrotArea.RimReturnPlaneDomain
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Maximum principle on embedded disks for an eventually bounded family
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
public lemma sheet_fills (h : ∀ i, AnalyticOnNhd ℂ (Y i) univ) : Fills (sheet l Y) := by
  intro D ψ y r p o g v b m
  have k : BoundedOn l Y (ψ '' sphere y r) :=
    BoundedOn.compact ((isCompact_sphere _ _).image_of_continuousOn
      (g.continuousOn.mono (sphere_subset_closedBall.trans b))) (m.image_subset.trans sheet_sub)
  obtain ⟨B,t⟩ := k
  have i : BoundedOn l Y (ψ '' ball y r) := by
    refine ⟨B,?_⟩
    filter_upwards [t] with a j
    rintro _ ⟨z,e,rfl⟩
    have A : AnalyticOnNhd ℂ (Y a ∘ ψ) (closure (ball y r)) :=
      fun x d ↦ (h _ _ (mem_univ _)).comp (g x (b (closure_ball_subset_closedBall d)))
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      A.differentiableOn.diffContOnCl ?_ (subset_closure e)
    rw [frontier_ball _ p.ne']
    exact fun z c ↦ j _ (mem_image_of_mem _ c)
  have l₁ := ball_subset_closedBall.trans b
  have l₂ := i.inside (open_image isOpen_ball (g.mono l₁) (v.mono l₁))
  have L : ψ '' closedBall y r ⊆ regularSet l Y := by
    rintro _ ⟨z,j,rfl⟩
    rcases (mem_closedBall.mp j).lt_or_eq with a|a
    · exact l₂ (mem_image_of_mem ψ (mem_ball.mpr a))
    exact sheet_sub (m (mem_sphere.mpr a))
  obtain ⟨w,e⟩ := (NormedSpace.sphere_nonempty.mpr p.le : (sphere y r).Nonempty)
  exact sheet_reach ((convex_closedBall y r).isPreconnected.image ψ
    (g.continuousOn.mono b)) (mem_image_of_mem ψ (sphere_subset_closedBall e)) (m e) L
    (mem_image_of_mem ψ (mem_closedBall_self p.le))

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
