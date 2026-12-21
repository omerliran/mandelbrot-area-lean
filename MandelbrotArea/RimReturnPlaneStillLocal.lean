module

public import MandelbrotArea.RimReturnPlaneStillCluster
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
/-!
# Coverage from one moving visit with many neighbors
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Still
open Revisit Pivot

/-- The neighborhood has a bounded number of labels and every
label there has a phase derivative bounded below. Later times
are included up to the same mass constraint. -/
public theorem local_count (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ N : ℕ, ∃ θ δ d : ℝ, 0 < θ ∧ 0 < δ ∧ 0 < d ∧
    ∀ {k i : ℕ} {R : ℝ}, Shielded c k B → ‖critical k c‖ < d → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c i*R ≤ L*‖critical k c‖^2 →
      moves c k i α R ε →
      ∀ I : Finset ℕ, (∀ j ∈ I, j ≤ k ∧ weights c j*R ≤ L*‖critical k c‖^2 ∧
        dist (critical j c) (critical i c) ≤ δ*‖critical k c‖) →
        I.card ≤ N ∧ ∀ j ∈ I, θ ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨δ,d,r,_,y,F⟩ := neighbors s f b t u p v e
  have t₁ : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨θ,h,g,j,G⟩ := weak s f b t₁ u p v (half_pos e)
  obtain ⟨N,H⟩ := Sweep.count b t₁ g
  refine ⟨N,θ,δ,min d h,g,r,lt_min y j,?_⟩
  rintro k i R U Y J Q A X W ⟨a,Z,E⟩ I L₀
  have M (l) (m : l ∈ I) : l ≤ k ∧ ‖critical l c‖ ≤ (T+1)*‖critical k c‖ ∧
      θ ≤ ‖dyn c (l+1)‖ := by
    obtain ⟨V,S,D⟩ := L₀ l m
    obtain ⟨O,P⟩ := F U (lt_min_iff.mp Y).1 J V Q A X W Z E D
    exact ⟨V,O,le_of_not_gt fun B₁ ↦ P.not_ge
      (G U (lt_min_iff.mp Y).2 V O B₁.le A X S _ Z)⟩
  exact ⟨H s U M,fun l m ↦ (M l m).2.2⟩

/-- Contrapositive at one moving visit. Any finite obstruction
may use an arbitrarily small parameter radius. -/
public theorem crowded (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε)
    (h : ∀ N : ℕ, ∀ δ d : ℝ, 0 < δ → 0 < d →
      ∃ k i : ℕ, ∃ R : ℝ, Shielded c k B ∧ ‖critical k c‖ < d ∧ i ≤ k ∧
        ‖critical i c‖ ≤ T*‖critical k c‖ ∧
        0 < R ∧ R ≤ proximity c k ∧ weights c i*R ≤ L*‖critical k c‖^2 ∧
        moves c k i α R ε ∧ ∃ I : Finset ℕ, N < I.card ∧
          ∀ j ∈ I, j ≤ k ∧ weights c j*R ≤ L*‖critical k c‖^2 ∧
            dist (critical j c) (critical i c) ≤ δ*‖critical k c‖) :
    Ample c := by
  by_contra f
  obtain ⟨N,_,δ,d,_,l,g,H⟩ := local_count s f b t u p v e
  obtain ⟨_,_,_,U,Y,J,Q,A,X,W,M,I,K,F⟩ := h N δ d l g
  exact K.not_ge (H U Y J Q A X W M I F).1
end Still
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
