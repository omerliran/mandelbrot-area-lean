module

public import MandelbrotArea.RimReturnPlanePolarTrace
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
# A single circle determines regularity around an isolated puncture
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo

/-- A circle in the seed suffices for the whole neighborhood of one
isolated excluded position. Only eventual shielding is needed. -/
public theorem isolate (s : InfiniteReturns c) (b : 1 ≤ B)
    (v : ∀ᶠ i in l, Shielded c (κ₀ i) B)
    (h : Isolated (Reach.clear l c κ₀) x) :
    ∃ r : ℝ, 0 < r ∧ sphere x r ⊆ Reach.clear l c κ₀ ∧
      ∀ {S W}, Protected l c κ₀ S W → sphere x r ⊆ S → ball x r ⊆ loose (frontier W) := by
  obtain ⟨R,η,N,y,_,a⟩ := isolated_count s b h
  obtain ⟨_,d,p,H⟩ := h
  let r := min d R
  have u := lt_min p y
  have j : ∀ z ∈ closedBall x r, z ≠ x → z ∈ Reach.clear l c κ₀ :=
    fun _ m ↦ H _ (closedBall_subset_closedBall (min_le_left _ _) m)
  have t : ∀ᶠ i in l, (visits c (κ₀ i) (κ₀ i) x r).card ≤ N := by
    filter_upwards [a,v] with i q e
    refine le_trans (Finset.card_le_card ?_) (q e).1
    intro n w
    obtain ⟨l,m⟩ := mem_visits.mp w
    exact mem_visits.mpr ⟨l,m.trans (min_le_right _ _)⟩
  refine ⟨r,u,fun _ m ↦ j _ (sphere_subset_closedBall m)
    (dist_pos.mp (u.trans_eq (mem_sphere.mp m).symm)),?_⟩
  intro S W w e z m
  have g := w.disks x r N u e t
  refine ⟨ball x r,isOpen_ball,m,?_⟩
  have E : ∀ y ∈ frontier W ∩ ball x r, y = x := by
    rintro y ⟨i,l⟩
    by_contra n
    rw [w.opened.frontier_eq] at i
    exact i.2 (g ⟨l,j y (ball_subset_closedBall l) n⟩)
  exact fun _ d _ _ y _ y₁ ↦ (E _ (d y)).trans (E _ (d y₁)).symm

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
