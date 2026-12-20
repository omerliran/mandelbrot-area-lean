module

public import MandelbrotArea.RimReturnPlaneSeparatorCommonDrop
public import MandelbrotArea.RimReturnGapSweepHole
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
# One bounded list of tests for all comparable visits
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

/-- Periods are stored by their index m = Q - 1. This set is defined
solely in terms of the critical orbit up to k and its derivatives. -/
@[expose] public def tests (c : ℂ) (k : ℕ) (A η : ℝ) : Finset ℕ :=
  (Finset.range (k+1)).filter fun m ↦ ‖critical m c‖ ≤ A*‖critical k c‖ ∧
    η ≤ ‖dyn c (m+1)‖

public theorem test_count (b : 1 ≤ B) (t : 1 ≤ A) (p : 0 < η) :
    ∃ J : ℕ, ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      (tests c k A η).card ≤ J := by
  obtain ⟨J,F⟩ := Sweep.count b t p
  refine ⟨J,fun s y ↦ F s y ?_⟩
  intro i w
  obtain ⟨l,h⟩ := Finset.mem_filter.mp w
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp l),h⟩

/-- Test the same positive period at an early weak visit and at the
endpoint, without solving any equation for a periodic point in the plane. -/
@[expose] public def Shares (c : ℂ) (k Q N : ℕ) (β ε : ℝ) : Prop :=
  ∃ i ≤ k, (N+1)*(i+1) ≤ k+1 ∧ ‖dyn c (i+1)‖ ≤ ε ∧
    dist (critical i c) (critical k c) ≤ ε*‖critical k c‖ ∧
      Quiet c k i Q N β ε ∧ Quiet c k k Q N β ε

public theorem entry (d : α ≤ 1) (p : 0 < κ₁) (q : κ₁ < 1)
    (I : i ≤ k) (Y : ‖critical i c‖ ≤ T*‖critical k c‖)
    (U : CommonPeriod c i h N α κ₁ β ε) :
    ∃ m ∈ tests c k (stretch (1-κ₁)*T) (κ₁^3/256),
      N*(m+1) < h ∧ Shares c i (m+1) N β ε := by
  obtain ⟨j,l,S,X,Z,Q,F,A,z,H⟩ := U
  have B₀ := H _ (Or.inl rfl)
  have B₁ := H _ (Or.inr rfl)
  obtain ⟨Q₀,_,M,_,W⟩ := Sweep.NearlyNeutral.bounds F
  have D := B₁.2.short
  refine ⟨Q-1,?_,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega),?_,?_⟩
    · rw [mul_assoc]
      exact W.trans (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) d).trans Y)
        (zero_le_one.trans (stretch_one p q)))
    · rw [Nat.sub_add_cancel Q₀]
      linarith only [M]
  rw [Nat.sub_add_cancel Q₀]
  exact ⟨A,j,l,S,X,Z,B₀.2,B₁.2⟩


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
