module

public import MandelbrotArea.RimReturnPlaneMotionRoute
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
# Continuation across the complement of countably many positions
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
public theorem target_plane (s : InfiniteReturns c)
    (h : (openTargets l c κ₀ ν₀)ᶜ.Countable)
    (o : (0:ℂ) ∈ openTargets l c κ₀ ν₀) :
    IsOpen (openTargets l c κ₀ ν₀) ∧ Dense (openTargets l c κ₀ ν₀) ∧
    ∀ x ∈ openTargets l c κ₀ ν₀, landable l c κ₀ ν₀ x := by
  let D := openTargets l c κ₀ ν₀
  let U := {x ∈ D | landable l c κ₀ ν₀ x}
  let V := {x ∈ D | ¬ landable l c κ₀ ν₀ x}
  have A : IsOpen D := by
    rw [Metric.isOpen_iff]
    intro x j
    obtain ⟨r,p,G⟩ := target_neighborhood s j
    exact ⟨r,p,fun y v ↦ (G y v).1⟩
  have B : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨j,q⟩
    obtain ⟨r,p,G⟩ := target_neighborhood s j
    exact ⟨r,p,fun y v ↦ ⟨(G y v).1,(G y v).2.mp q⟩⟩
  have C : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro x ⟨j,q⟩
    obtain ⟨r,p,G⟩ := target_neighborhood s j
    exact ⟨r,p,fun y v ↦ ⟨(G y v).1,fun e ↦ q ((G y v).2.mpr e)⟩⟩
  have N : IsTotallyDisconnected Dᶜ :=
    add_countable isClosed_empty isTotallyDisconnected_empty (h.mono sdiff_subset)
  have F := exterior_connected A.isClosed_compl N
  have J := dense_outside N
  rw [compl_compl] at F J
  have X : Disjoint U V := disjoint_left.mpr (fun _ u v ↦ v.2 u.2)
  have G : D ⊆ U ∪ V := by
    intro x i
    by_cases j : landable l c κ₀ ν₀ x
    · exact Or.inl ⟨i,j⟩
    exact Or.inr ⟨i,j⟩
  have L := F.subset_left_of_subset_union B C X G ⟨0,o,o,landable_zero⟩
  exact ⟨A,J,fun _ x ↦ (L x).2⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
