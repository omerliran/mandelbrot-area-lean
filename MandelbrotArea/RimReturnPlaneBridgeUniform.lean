module

public import MandelbrotArea.RimReturnPlaneBridgeVisits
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
# Uniform prefix separation and depth on compact subsets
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
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

public lemma compact_gap (m : IsCompact W) (g : W ⊆ Reach.clear l c κ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ x ∈ W, separated c (κ₀ i) (κ₀ i+1) x δ := by
  refine m.induction_on (p := fun V ↦ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l,
    ∀ x ∈ V, separated c (κ₀ i) (κ₀ i+1) x δ)
    ⟨1,one_pos,Eventually.of_forall (by simp)⟩ ?_ ?_ ?_
  · rintro U V a ⟨δ,p,H⟩
    exact ⟨δ,p,H.mono fun _ f x u ↦ f x (a u)⟩
  · rintro U V ⟨r,p,H⟩ ⟨d,q,Y⟩
    refine ⟨_,lt_min p q,?_⟩
    filter_upwards [H,Y] with i h y x a
    rcases a with a|a
    · exact (h x a).shrink (by simp)
    · exact (y x a).shrink (by simp)
  intro x a
  obtain ⟨r,p,h⟩ := g a
  refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos p)),_,
    half_pos p,?_⟩
  filter_upwards [h] with i Q y Y
  exact Q.shrink (by linarith only [mem_ball.mp Y])

public lemma compact_after (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Fine l c κ₀ B T η) (m : IsCompact W) (g : W ⊆ Reach.clear l c κ₀) (A : ℝ) :
    ∀ᶠ i in l, ∀ j, Moment.point c (κ₀ i) j ∈ W → After c (κ₀ i) A j := by
  refine m.induction_on (p := fun V ↦ ∀ᶠ i in l, ∀ j,
    Moment.point c (κ₀ i) j ∈ V → After c (κ₀ i) A j)
    (Eventually.of_forall (by simp))
    (fun _ _ a H ↦ H.mono fun _ F j q ↦ F j (a q)) ?_ ?_
  · intro U V R Q
    filter_upwards [R,Q] with i f y j Y
    exact Y.elim (f j) (y j)
  intro x a
  obtain ⟨ρ,p,H⟩ := h.after s b t e (g a)
  exact ⟨ball x ρ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x p),
    (H A).mono fun _ F j q ↦ F j (mem_ball.mp q).le⟩

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
