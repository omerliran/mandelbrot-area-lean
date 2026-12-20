module

public import MandelbrotArea.RimReturnPlaneSeparatorWeightedNear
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
# Simultaneous rigidity on a neighborhood of every weak visit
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

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- Choose one period at a weak visit and follow that same period
at every later visit in its neighborhood. -/
public theorem all_near_base (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, ∃ J : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      (∀ k, Shielded c k B → Base c k (α*‖critical k c‖)) ∧
      (∀ k, Shielded c k B → (periods c k (α*‖critical k c‖) κ).card < J) ∧
      ∀ {A : ℕ}, 0 < A → ∀ {β ε : ℝ}, 0 < β → β < 1 → 0 < ε → ∀ N : ℕ,
      ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, Shielded c k B →
        ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
          ∃ Q ∈ periods c k (α*‖critical k c‖) κ, ∃ z, ∀ j, i ≤ j → j ≤ k →
            ‖critical j c‖ ≤ T*‖critical k c‖ →
            dist (critical i c) (critical j c) ≤ θ*‖critical k c‖ → Available c A k j →
            Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j (Q,z) ∧
            Repeated c k j Q N β ε θ := by
  obtain ⟨α,κ,J,o,d,e,v,V₀,H,Y⟩ := weighted_near_base s b t
  refine ⟨α,κ,J,o,d,e,v,V₀,H,?_⟩
  intro A a β ε p q u N
  obtain ⟨_,θ,r,G⟩ := Y a p q u N
  refine ⟨θ,r,?_⟩
  filter_upwards [G] with k g h i l B₁ X
  obtain ⟨y,w,V,C,⟨j,j₁⟩,_,D⟩ := g h {i} (fun _ ↦ 1)
    (by simpa using (show i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧
      ‖dyn c (i+1)‖ ≤ θ from ⟨l,B₁,X⟩))
    (by simp) (by simp)
  have R := Finset.mem_singleton.mp (C j₁)
  subst j
  exact ⟨y.1,w,y.2,D _ j₁⟩



public theorem all_near (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, ∃ J : ℕ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      (∀ k, Shielded c k B → (periods c k (α*‖critical k c‖) κ).card < J) ∧
      ∀ {A : ℕ}, 0 < A → ∀ {β ε : ℝ}, 0 < β → β < 1 → 0 < ε → ∀ N : ℕ,
      ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, Shielded c k B →
        ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
          ∃ Q ∈ periods c k (α*‖critical k c‖) κ, ∃ z, ∀ j, i ≤ j → j ≤ k →
            ‖critical j c‖ ≤ T*‖critical k c‖ →
            dist (critical i c) (critical j c) ≤ θ*‖critical k c‖ → Available c A k j →
            Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j (Q,z) ∧
            Quiet c k j Q N β ε := by
  obtain ⟨α,κ,J,o,d,e,v,_,H,Y⟩ := all_near_base s b t
  refine ⟨α,κ,J,o,d,e,v,H,?_⟩
  intro A z β ε p q u N
  obtain ⟨θ,r,F⟩ := Y z p q u N
  refine ⟨θ,r,?_⟩
  filter_upwards [F] with k L K i U X G
  obtain ⟨Q,W,x,D⟩ := L K i U X G
  refine ⟨Q,W,x,?_⟩
  intro j l m t₀ H₁ P₁
  have h := D j l m t₀ H₁ P₁
  exact ⟨h.1,h.2.toQuiet⟩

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
