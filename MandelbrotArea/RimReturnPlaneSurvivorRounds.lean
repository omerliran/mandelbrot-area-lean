module

public import MandelbrotArea.RimReturnPlaneDeliveryCoverage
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
# Arbitrary numbers of returns before a target is reached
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Points making n positive returns to E before hitting U. -/
@[expose] public def level (c : ℂ) (U E : Set ℂ) : ℕ → Set ℂ
  | 0 => E
  | n+1 => Exterior.Sweep.source c (E ∪ U) (level c U E n) \ U

public lemma level.subset (n : ℕ) : level c U E n ⊆ E := by
  cases n with
  | zero => exact Subset.rfl
  | succ n => exact fun _ m ↦ m.1.1.resolve_right m.2

public lemma level.measurable (m : MeasurableSet U) (q : MeasurableSet E) (n : ℕ) :
    MeasurableSet (level c U E n) := by
  induction n with
  | zero => exact q
  | succ n ih => exact (Exterior.Sweep.measured c (q.union m) ih).diff m

/-- The return times are not bounded in terms of k. All times strictly
before the final return avoid the target. -/
@[expose] public def rounds (c : ℂ) (U E : Set ℂ) (n : ℕ) :=
  ∃ z : ℂ, ∃ t : ℕ → ℕ, t 0 = 0 ∧ StrictMono t ∧
    (∀ i ≤ n, (quad c)^[t i] z ∈ E) ∧ ∀ j < t n, (quad c)^[j] z ∉ U

public theorem level.rounds_of (m : z ∈ level c U E n) : rounds c U E n := by
  suffices ∃ t : ℕ → ℕ, t 0 = 0 ∧ StrictMono t ∧
      (∀ i ≤ n, (quad c)^[t i] z ∈ E) ∧ ∀ j < t n, (quad c)^[j] z ∉ U from ⟨z,this⟩
  induction n generalizing z with
  | zero =>
    exact ⟨id,rfl,strictMono_id,fun i l ↦ by rw [Nat.eq_zero_of_le_zero l];exact m,
      fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    have Z := level.subset (n+1) m
    obtain ⟨k,p,q,w⟩ := Exterior.Sweep.first m.1
    obtain ⟨t,o,a,d,h⟩ := ih q
    let T : ℕ → ℕ := fun i ↦ Nat.casesOn i 0 (fun j ↦ t j+k)
    refine ⟨T,rfl,strictMono_nat_of_lt_succ ?_,?_,?_⟩
    · rintro (_|i)
      · change 0 < t 0+k
        omega
      exact Nat.add_lt_add_right (a (Nat.lt_succ_self i)) _
    · rintro (_|i) u
      · exact Z
      change (quad c)^[t i+k] z ∈ E
      rw [iterate_add_apply]
      exact d i (by omega)
    intro j b
    change j < t n+k at b
    rcases lt_or_ge j k with r|r
    · rcases j.eq_zero_or_pos with s|s
      · subst j;exact m.2
      exact fun v ↦ w j s r (Or.inr v)
    have g := h (j-k) (by omega)
    rwa [← iterate_add_apply,Nat.sub_add_cancel r] at g

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
