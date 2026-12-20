module

public import MandelbrotArea.RimReturnPlaneOrderedExcursions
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
import Mathlib.Combinatorics.Pigeonhole

/-!
# Comparing complex derivatives on a large sublist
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
/-- Any sufficiently large list has a sublist on which all the
complex derivatives agree to the requested relative accuracy. -/
public theorem narrow (e : 0 < ε) :
    ∃ K : ℕ, ∀ {c u o : ℂ} {R α : ℝ} {j M : ℕ},
      InfiniteReturns c → K*M < (actual c u o R α j).card →
      ∃ I ⊆ actual c u o R α j, M < I.card ∧
        ∀ i ∈ I, ∀ m ∈ I, dist (dyn c i) (dyn c m) < ε*‖dyn c i‖ := by
  obtain ⟨S,_,t,H⟩ := (isCompact_closedBall (0:ℂ) 48).finite_cover_balls
    (show 0 < ε/16 by positivity)
  refine ⟨t.toFinset.card,?_⟩
  intro c u o R α j M s h
  let A := actual c u o R α j
  let g := fun i ↦ dyn c i / dyn c j
  have p := norm_pos_iff.mpr (s.nonzero j)
  have w (i) (v : i ∈ A) : ∃ x ∈ t.toFinset, g i ∈ ball x (ε/16) := by
    have a : g i ∈ closedBall (0:ℂ) 48 := by
      unfold g
      rw [mem_closedBall_zero_iff,norm_div,div_le_iff₀ p]
      exact (Finset.mem_filter.mp v).2.2.2.1.le
    obtain ⟨x,q⟩ := mem_iUnion.mp (H a)
    obtain ⟨v,k⟩ := mem_iUnion.mp q
    exact ⟨x,t.mem_toFinset.mpr v,k⟩
  choose! f m r using w
  obtain ⟨x,_,l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to m h
  refine ⟨_,Finset.filter_subset (fun i ↦ f i = x) A,l,?_⟩
  intro i a k b
  obtain ⟨u₁,y⟩ := Finset.mem_filter.mp a
  obtain ⟨u₂,z⟩ := Finset.mem_filter.mp b
  have k₁ := mem_ball.mp (r i u₁)
  have k₂ := mem_ball.mp (r k u₂)
  rw [y] at k₁
  rw [z] at k₂
  have k₃ : dist (g i) (g k) < ε/8 := by
    linarith only [k₁,k₂,dist_triangle_right (g i) (g k) x]
  unfold g at k₃
  rw [dist_eq_norm,← sub_div,norm_div,← dist_eq_norm,div_lt_iff₀ p] at k₃
  linarith only [k₃,mul_lt_mul_of_pos_left (Finset.mem_filter.mp u₁).2.2.1 e]

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
