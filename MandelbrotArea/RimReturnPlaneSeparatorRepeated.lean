module

public import MandelbrotArea.RimReturnPlaneSeparatorUpperSlope
public import MandelbrotArea.RimReturnPlaneSeparatorQuiet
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
# A test for additional repetitions using measured errors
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- This single-parameter implication accepts a new number of
passes after measuring both errors. -/
@[expose] public def ValidPasses (a : ℂ) (i Q : ℕ) (o : ℂ) (γ : ℝ) : Prop :=
  ∀ {n : ℕ} {d : ℝ}, 0 < n →
    dist (o*(critical (i+Q) a / critical i a)) 1 ≤ d → (n:ℝ)^2*d ≤ γ →
    ‖deriv ((quad a)^[Q]) (critical i a)‖ ≤ 1 + 1/(4*(n:ℝ)) →
    (∀ m : ℕ, 0 < m → m ≤ n →
      dist (o*(critical (i+m*Q) a / critical i a)) 1 ≤ 2*(m:ℝ)*d) ∧
    ∀ j ≤ i+(n+1)*Q, critical j a ≠ 0

/-- In addition to the fixed number of requested passes, a
posteriori bounds are available with the same sign on the same disk. -/
public structure Repeated (c : ℂ) (k i Q N : ℕ) (β ε γ : ℝ) : Prop
    extends Quiet c k i Q N β ε where
  passes : ∃ o : ℂ, o^2 = 1 ∧ ∀ a ∈ closedBall c (β*proximity c k),
    ValidPasses a i Q o γ ∧
      ∀ m : ℕ, 0 < m → m ≤ N →
        dist (o*(critical (i+m*Q) a / critical i a)) 1 ≤ ε

public lemma Repeated.reduce (w : Repeated c k i Q N β ε θ) (h : d ≤ θ) :
    Repeated c k i Q N β ε d := by
  obtain ⟨o,u,F⟩ := w.passes
  refine ⟨w.toQuiet,o,u,?_⟩
  intro a A
  have G := F a A
  refine ⟨?_,G.2⟩
  intro n x p q r
  exact G.1 p q (r.trans h)

/-- Measuring both errors throughout the smaller disk bounds the
distance to every center through one further period. -/
public theorem Repeated.distance (w : Repeated c k i Q N β ε θ) :
    ∃ o : ℂ, o^2 = 1 ∧ ∀ n : ℕ, 0 < n →
    (∀ a ∈ closedBall c (β*proximity c k),
      (n:ℝ)^2 * dist (o*(critical (i+Q) a / critical i a)) 1 ≤ θ ∧
      ‖deriv ((quad a)^[Q]) (critical i a)‖ ≤ 1 + 1/(4*(n:ℝ))) →
       β*proximity c k ≤ proximity c (i+(n+1)*Q) := by
  obtain ⟨o,u,F⟩ := w.passes
  refine ⟨o,u,?_⟩
  intro n p H
  apply distance_lower
  intro a h j l₀
  have y := ball_subset_closedBall h
  exact ((F a y).1 p le_rfl (H a y).1 (H a y).2).2 j (Nat.le_of_lt_succ l₀)

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
