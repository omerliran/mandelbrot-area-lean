module

public import MandelbrotArea.RimReturnPlaneOrderedNarrow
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
# Arbitrarily long gaps between comparable derivatives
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
/-- Translate the single block estimate without locating the
start of the interval relative to the original prefix. -/
public lemma span_cap {I : Finset ℕ} {M : ℕ}
    (h : ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, j-i ≤ k) → J.card ≤ M)
    (d : ∀ i ∈ I, n ≤ i ∧ i < n+N*(k+1)) : I.card ≤ N*M := by
  induction N generalizing I with
  | zero =>
    have e : I = ∅ := Finset.eq_empty_of_forall_notMem fun i g ↦ by
      have := d i g
      rw [Nat.zero_mul,Nat.add_zero] at this
      exact this.2.not_ge this.1
    simp [e]
  | succ N ih =>
    let P := fun i ↦ i < n+N*(k+1)
    let J := I.filter P
    let K := I.filter fun i ↦ ¬P i
    have u : J ⊆ I := Finset.filter_subset ..
    have v : K ⊆ I := Finset.filter_subset ..
    have a := ih (I:=J) (fun A m ↦ h A (m.trans u))
      (fun i g ↦ ⟨(d _ (u g)).1,(Finset.mem_filter.mp g).2⟩)
    have b : K.card ≤ M := by
      apply h K v
      intro i p j q
      have t : ¬i < n+N*(k+1) := (Finset.mem_filter.mp p).2
      have w := (d _ (v q)).2
      rw [Nat.succ_mul] at w
      omega
    have E : J.card+K.card = I.card := Finset.card_filter_add_card_filter_not P
    rw [← E,Nat.succ_mul]
    exact Nat.add_le_add a b

public lemma far_pair {I : Finset ℕ} {M : ℕ}
    (h : ∀ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, j-i ≤ k) → J.card ≤ M)
    (l : (N+1)*M < I.card) :
    ∃ i ∈ I, ∃ j ∈ I, i+N*(k+1) < j := by
  have t := Finset.card_pos.mp ((Nat.zero_le _).trans_lt l)
  let i := I.min' t
  by_contra! d
  apply l.not_ge
  apply span_cap (n:=i) h
  intro j q
  have u := d i (I.min'_mem t) j q
  rw [Nat.succ_mul]
  exact ⟨I.min'_le j q,by omega⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
