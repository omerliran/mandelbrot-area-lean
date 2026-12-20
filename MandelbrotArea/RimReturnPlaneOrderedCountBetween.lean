module

public import MandelbrotArea.RimReturnPlaneOrderedNoEarly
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
# Counting intervening visits in disjoint time intervals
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
/-- A disjoint count of intervening visits. -/
public lemma count_between {I J : Finset ℕ}
    (g : ∀ i ∈ I, ∀ j ∈ I, i < j → N ≤ (J.filter fun a ↦ i < a ∧ a < j).card) :
    N * (I.card - 1) ≤ J.card := by
  induction I using Finset.strongInductionOn generalizing J with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|q
    · simp [h]
    let j := I.max' q
    have H : j ∈ I := I.max'_mem q
    let S := I.erase j
    have e : S.card = I.card - 1 := Finset.card_erase_of_mem H
    rw [← e]
    rcases S.eq_empty_or_nonempty with a|a
    · simp [a]
    let i := S.max' a
    have h : i ∈ S := S.max'_mem a
    have X (k) (b : k ∈ S) : k ∈ I := (Finset.mem_erase.mp b).2
    have t : i < j := lt_of_le_of_ne (I.le_max' _ (X i h)) (Finset.mem_erase.mp h).1
    let W := J.filter fun a ↦ a ≤ i
    let V := J.filter fun a ↦ i < a ∧ a < j
    have v : N ≤ V.card := g i (X _ h) j H t
    have Y : N * (S.card-1) ≤ W.card := by
      apply ih S (Finset.erase_ssubset H)
      intro x u y m d
      apply le_trans (g x (X _ u) y (X _ m) d)
      apply Finset.card_le_card
      intro z l
      obtain ⟨r,b,c⟩ := Finset.mem_filter.mp l
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨r,c.le.trans (S.le_max' _ m)⟩,b,c⟩
    have L : Disjoint W V := by
      rw [Finset.disjoint_left]
      intro z r q
      exact (Finset.mem_filter.mp q).2.1.not_ge (Finset.mem_filter.mp r).2
    have T := Finset.card_le_card (show W ∪ V ⊆ J from
      Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
    rw [Finset.card_union_of_disjoint L] at T
    have f := Finset.card_pos.mpr a
    rw [show S.card = S.card - 1 + 1 by omega, Nat.mul_succ]
    exact le_trans (Nat.add_le_add Y v) T

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
