module

public import MandelbrotArea.RimReturnPlaneTurningSingle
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
# Distinct parameters with prescribed orbit data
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
namespace Turning
open Revisit Pivot Still

/-- Two consequences of nonlinear motion. Both parameters are
different from the base parameter. The first one has an exact
reciprocal-sum cancellation and the second repeats the base value. -/
@[expose] public def witness (c : ℂ) (n : ℕ) (r : ℝ) : Prop :=
  (∃ z ∈ ball c r, z ≠ c ∧ deriv (critical n) z = 0 ∧
    dyn z n ≠ 0 ∧ partialSum z (n+1) = 0) ∧
  ∃ w ∈ ball c r, w ≠ c ∧ critical n w = critical n c

/-- A single collision detected by a moving later label forces
witnesses for **every** moving bounded label. The tested label can
come later still and can use its own radius. -/
public theorem all_visits (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (o : 0 < δ) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∀ {k i j : ℕ} {R : ℝ},
      Shielded c k B → ‖critical k c‖ < d → i < j → j ≤ k →
      ‖critical j c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c j*R ≤ L*‖critical k c‖^2 →
      Still.moves c k j α R ε →
      dist (critical i c) (critical j c) ≤ ρ*‖critical k c‖ →
      ∀ {n : ℕ} {X : ℝ}, n ≤ k → ‖critical n c‖ ≤ T*‖critical k c‖ →
        0 < X → X ≤ proximity c k → weights c n*X ≤ L*‖critical k c‖^2 →
        Still.moves c k n α X ε → witness c n (δ*X) := by
  obtain ⟨η,d,l,m,H⟩ := orbit s f b t u p v e o
  obtain ⟨ρ,a,j₀,q,F⟩ := collision s f b t u p v e l
  obtain ⟨d₀,N,Z⟩ := regular s t
  refine ⟨ρ,min a (min d d₀),j₀,lt_min q (lt_min m N),?_⟩
  intro k i j R U Y I J Q y D W M C n X G B₀ A V E L₀
  obtain ⟨Y₁,Y₂⟩ := lt_min_iff.mp Y
  obtain ⟨Y₃,Y₄⟩ := lt_min_iff.mp Y₂
  have S := F U Y₁ I J Q y D W M C
  obtain ⟨⟨z,P,K,O,T₀⟩,w,h,H₀⟩ := H U Y₃ S G B₀ A V E L₀
  have B₁ := Z Y₄ B₀
  have w₀ : w ≠ c := by
    rintro rfl
    rw [dslope_same] at H₀
    exact B₁ H₀
  refine ⟨⟨z,P,fun l ↦ B₁ (l ▸ K),K,O,T₀⟩,w,h,w₀,?_⟩
  exact sub_eq_zero.mp (by rw [← sub_smul_dslope,H₀,smul_zero])
end Turning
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
