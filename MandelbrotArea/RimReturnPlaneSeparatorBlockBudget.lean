module

public import MandelbrotArea.RimReturnPlaneSeparatorExcludeBlocks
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
# A single bound before choosing the number of passes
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

namespace GuardedLag
variable {σ₁ : ι → ℂ}

/-- One-block control on the parameter disk, independent of
how many times the block will be used. -/
public theorem block (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ v in l, ∀ a ∈ closedBall c (α*proximity c (κ₀ v)),
      (∀ n ≤ I₀ v, critical n a ≠ 0) ∧
      ∀ t : ℕ, 0 < t → t ≤ J₁ v-I₀ v → ∀ x, (quad a)^[t] x = 0 →
        ‖critical (I₀ v) a‖ ≤ K * dist (critical (I₀ v) a) x := by
  obtain ⟨β₁,u,r⟩ := exists_between q
  obtain ⟨K,e,F⟩ := w.separate 1
  let H := 2*α/(β₁-α)
  refine ⟨Punctures.cost H K,Punctures.cost_one e H,?_⟩
  filter_upwards [w.room _ (p.trans u) r 1,F] with v h G a W
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C := slice_core s (κ₀ v) u
  refine ⟨fun n z ↦ h _ (C.inside W) n (by omega),?_⟩
  intro t t₀ t₁ x X
  exact moved_separation h (mul_pos p S).le C W e
    (fun d w ↦ G d (by omega)) t₀ (by omega) X

public lemma budget (p : 0 < R) (v : 0 < M) (e : 1 ≤ K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ} {d : ℝ}, 0 < N → 0 ≤ d →
      (N:ℝ)^2*d ≤ γ → 2*(N:ℝ)*d < R/2 ∧
        128*M*(N:ℝ)^2*d ≤ R^2 ∧ 2*(N:ℝ)*d < 1/K := by
  let γ := min (R/8) (min (R^2/(128*M)) (1/(4*K)))
  have y := one_pos.trans_le e
  have u : 0 < γ := by unfold γ; positivity
  refine ⟨γ,u,?_⟩
  intro N d n w h
  have r : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have A : (N:ℝ)*d ≤ γ := (mul_le_mul_of_nonneg_right (le_self_pow₀ r
    (by decide : (2:ℕ) ≠ 0)) w).trans h
  have L : γ ≤ 1/(4*K) := (min_le_right ..).trans (min_le_right ..)
  have C : γ ≤ R^2/(128*M) := (min_le_right ..).trans (min_le_left ..)
  refine ⟨by linarith only [A,show γ ≤ R/8 from min_le_left ..,p],?_,?_⟩
  · rw [mul_assoc (128*M)]
    exact (le_div_iff₀' (by positivity)).mp (h.trans C)
  have G : 1/K = 4*(1/(4*K)) := by field_simp
  linarith only [A,L,G,u]

end GuardedLag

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
