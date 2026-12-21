module

public import MandelbrotArea.RimReturnPlaneResponseCenters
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
# Variation on disjoint intervals of a finite orbit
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

/-- A finite family of disjoint half-open intervals [i,j) inside
[0,n). Adjacent intervals may touch. -/
public structure Separate (n : ℕ) (I : Finset (ℕ × ℕ)) : Prop where
  bounds : ∀ t ∈ I, t.1 < t.2 ∧ t.2 ≤ n
  apart : ∀ t ∈ I, ∀ z ∈ I, t ≠ z → t.2 ≤ z.1 ∨ z.2 ≤ t.1

public lemma vacuous (n : ℕ) : Separate n ∅ :=
  ⟨by simp,by simp⟩

public lemma extend (h : Separate n I₂) (v : n ≤ k) : Separate k I₂ :=
  ⟨fun t y ↦ ⟨(h.bounds t y).1,(h.bounds t y).2.trans v⟩,h.apart⟩

public lemma append (h : Separate i I₂) (v : i < j) :
    (i,j) ∉ I₂ ∧ Separate j (insert (i,j) I₂) := by
  have A := extend h v.le
  refine ⟨fun y ↦ v.not_ge (h.bounds _ y).2,⟨?_,?_⟩⟩
  · intro t y
    rcases Finset.mem_insert.mp y with rfl|y
    · exact ⟨v,le_rfl⟩
    exact A.bounds _ y
  intro t y z l w
  rcases Finset.mem_insert.mp y with rfl|y <;> rcases Finset.mem_insert.mp l with rfl|l
  · exact (w rfl).elim
  · exact .inr (h.bounds _ l).2
  · exact .inl (h.bounds _ y).2
  exact h.apart _ y _ l w

/-- Telescoping on selected intervals only. -/
public theorem disjoint_sum (h : Separate n I₂) (a : Monotone V₀)
    (p : ∀ t ∈ I₂, g₀ t ≤ V₀ t.2 - V₀ t.1) :
    ∑ t ∈ I₂, g₀ t ≤ V₀ n - V₀ 0 := by
  induction I₂ using Finset.induction_on_max_value (fun t : ℕ × ℕ ↦ t.2) generalizing n with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (a (Nat.zero_le _))
  | insert t S r o ih =>
    have H : Separate t.1 S := by
      refine ⟨?_,fun x l y q ↦ h.apart x (Finset.mem_insert_of_mem l)
        y (Finset.mem_insert_of_mem q)⟩
      intro x l
      have b : x ∈ insert t S := Finset.mem_insert_of_mem l
      refine ⟨(h.bounds x b).1,?_⟩
      have D := h.apart x b t (Finset.mem_insert_self ..) (by rintro rfl;exact r l)
      exact D.resolve_right (not_le.mpr ((h.bounds x b).1.trans_le (o x l)))
    have K := ih H (fun x l ↦ p _ (Finset.mem_insert_of_mem l))
    rw [Finset.sum_insert r]
    linarith only [K,p t (Finset.mem_insert_self ..),a (h.bounds t (Finset.mem_insert_self ..)).2]
end Intervals
end Response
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
