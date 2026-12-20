module

public import MandelbrotArea.RimReturnPlaneSeparatorPeriodTests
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
# Coverage using one bounded list at both endpoints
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

public theorem list_drop (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, ∃ J : ℕ, 1 ≤ A ∧ 0 < η ∧
      (∀ k, Shielded c k B → (tests c k A η).card ≤ J) ∧
      ∀ {δ β ε C : ℝ}, 0 < δ → 0 < β → β < 1 → 0 < ε → 0 < C → ∀ N : ℕ,
      ∀ᶠ k : ℕ in atTop, ∀ {i n : ℕ}, Shielded c k B → i < k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → i ≤ n → k-i ≤ n+1 →
        (1+δ)*proximity c k ≤ proximity c n →
        ∃ m ∈ tests c k A η, N*(m+1) < k-i ∧
          ((C*‖dyn c (i+1)‖ < ‖dyn c (k+1)‖ ∧ Shares c i (m+1) N β ε) ∨
            Shares c k (m+1) N β ε) := by
  obtain ⟨α,κ,_,d,p,q,H⟩ := common_drop s f b t
  have u := one_le_mul_of_one_le_of_one_le (stretch_one p q) t
  have v : 0 < κ^3/256 := by positivity
  obtain ⟨J,L⟩ := test_count b u v
  refine ⟨_,_,J,u,v,fun _ y ↦ L s y,?_⟩
  intro δ β ε C h a r e w N
  filter_upwards [H h a r e w N] with k G i n y I X V U D
  rcases G y I X V U D with ⟨K,A₀⟩ | A₀
  · obtain ⟨m,M₀,F,Y⟩ := entry d p q I.le X A₀
    exact ⟨m,M₀,F,Or.inl ⟨K,Y⟩⟩
  obtain ⟨m,M₀,F,Y⟩ := entry d p q (le_refl k)
    (le_mul_of_one_le_left (norm_nonneg _) t) A₀
  exact ⟨m,M₀,F,Or.inr Y⟩

public theorem list_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < δ) (g : 0 < β) (q : β < 1) (u : 0 < ε) (w : 0 < C) (N : ℕ)
    (h : ∀ A η : ℝ, 1 ≤ A → 0 < η → ∃ᶠ k in atTop, Shielded c k B ∧
      ∃ i n : ℕ, i < k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ i ≤ n ∧ k-i ≤ n+1 ∧
      (1+δ)*proximity c k ≤ proximity c n ∧
      ∀ m ∈ tests c k A η, N*(m+1) < k-i →
        (C*‖dyn c (i+1)‖ < ‖dyn c (k+1)‖ → ¬Shares c i (m+1) N β ε) ∧
        ¬Shares c k (m+1) N β ε) : Ample c := by
  by_contra f
  obtain ⟨A,η,_,a,e,_,L⟩ := list_drop s f b t
  obtain ⟨k,⟨y,i,n,I,X,V,U,D,W⟩,F⟩ :=
    ((h _ _ a e).and_eventually (L p g q u w N)).exists
  obtain ⟨m,M₀,G,Y⟩ := F y I X V U D
  exact Y.elim (fun l ↦ (W m M₀ G).1 l.1 l.2) (W m M₀ G).2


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
