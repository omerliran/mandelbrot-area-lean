module

public import MandelbrotArea.RimReturnPlaneClearFraction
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

/-!
# Clear dynamical disks for all fixed multiples of a prefix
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

/-- Early indices are tested only if their exit derivative reaches
the specified threshold. -/
@[expose] public def Absent (c : ℂ) (k h : ℕ) (A η : ℝ) : Prop :=
  ∀ j < h, η ≤ ‖dyn c (j+1)‖ → A*‖critical k c‖ < ‖critical j c‖

/-- Fix a time multiplier and a spatial enlargement independently.
An initial segment without a strong visit then clears the enlarged
phase disk through the longer time. -/
public theorem missing (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (a : 1 ≤ C) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h n : ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      Absent c k h A η → n ≤ N*(h+1) →
      ∀ x ∈ zeros c n, C*‖critical k c‖^2 < dist x c := by
  obtain ⟨A,η,d,t,p,q,H⟩ := fraction s f b a (N+2)
  refine ⟨A,η,d,t,p,q,?_⟩
  rintro k h n U Y Z m x ⟨i,g,X⟩
  by_contra! D
  obtain ⟨j,l,W,E⟩ := H U Y X D
  have V : j < h := by
    by_contra! Q
    have R := (Nat.mul_le_mul_left (N+2) (Nat.succ_le_succ Q)).trans
      (l.trans (min_le_left ..))
    change (N+2)*(h+1) ≤ i+1 at R
    rw [add_mul] at R
    omega
  exact (Z _ V E).not_ge W

public theorem protected_prefix (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (a : 1 ≤ C) (N : ℕ) :
    ∃ A η d : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < d ∧ ∀ {k h n : ℕ},
      Shielded c k B → ‖critical k c‖ < d →
      Absent c k h A η → n ≤ N*(h+1) →
      LastDisk.Clear c (n+1) (Real.sqrt (C*‖critical k c‖^2)) := by
  obtain ⟨A,η,d,t,p,q,H⟩ := missing s f b
    (one_le_mul_of_one_le_of_one_le LastDisk.width_one a) N
  refine ⟨A,η,d,t,p,q,?_⟩
  intro k h n U Y Z m
  have R := mul_pos (one_pos.trans_le a) (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k)))
  refine ⟨Real.sqrt_pos.mpr R,?_⟩
  intro i l x X
  rw [Real.sq_sqrt R.le,← mul_assoc]
  exact H U Y Z m x ⟨i,Nat.le_of_lt_succ l,X⟩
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
