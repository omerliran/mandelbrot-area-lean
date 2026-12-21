module

public import MandelbrotArea.RimReturnPlaneStillMotion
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
# Only a bounded number of moving positions or large Taylor coefficients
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

/-- A return is counted if its position can move by more than
the tolerance anywhere in the specified parameter disk. -/
@[expose] public def moves (c : ℂ) (k i : ℕ) (α R ε : ℝ) : Prop :=
  ∃ a ∈ closedBall c (α*R), ε*‖critical k c‖ < ‖critical i a-critical i c‖

/-- There is a bounded number of exceptional labels. The parameter
sample and even the permitted radius can differ from visit to visit. -/
public theorem few (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ N : ℕ, ∃ d > (0:ℝ), ∀ {k : ℕ} {I : Finset ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧
        ∃ R > (0:ℝ), R ≤ proximity c k ∧ weights c i*R ≤ L*‖critical k c‖^2 ∧
          moves c k i α R ε) → I.card ≤ N := by
  obtain ⟨θ,d,h,q,G⟩ := weak s f b t u p v e
  obtain ⟨N,H⟩ := Sweep.count b t h
  refine ⟨N,d,q,?_⟩
  intro k I U Y F
  apply H s U
  intro i y
  obtain ⟨J,Z,R,r,X,W,a,A,D⟩ := F i y
  refine ⟨J,Z,le_of_not_gt ?_⟩
  exact fun l ↦ D.not_ge (G U Y J Z l.le r X W _ A)

/-- Arbitrary positive Taylor degrees are allowed at each label.
All labels in the test can use different radii. -/
public theorem few_derivatives (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ N : ℕ, ∃ d > (0:ℝ), ∀ {k : ℕ} {I : Finset ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧
        ∃ R > (0:ℝ), R ≤ proximity c k ∧ weights c i*R ≤ L*‖critical k c‖^2 ∧
          ∃ j > (0:ℕ), (j.factorial:ℝ)*(ε*‖critical k c‖) <
            (α*R)^j*‖iteratedDeriv j (critical i) c‖) → I.card ≤ N := by
  obtain ⟨N,d,q,H⟩ := few s f b t u p v e
  refine ⟨N,d,q,?_⟩
  intro k I U Y F
  apply H U Y
  intro i x
  obtain ⟨J,Z,R,r,X,W,j,g,D⟩ := F i x
  refine ⟨J,Z,R,r,X,W,?_⟩
  unfold moves
  by_contra! h
  have n := norm_pos_iff.mpr (s.no_center i)
  have a := Pivot.cauchy (c:=c) (i:=i) (ε:=ε*‖critical k c‖/‖critical i c‖)
    (mul_pos p r) (by rw [div_mul_cancel₀ _ n.ne']; exact h) j g
  rw [div_mul_cancel₀ _ n.ne'] at a
  exact D.not_ge a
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
