module

public import MandelbrotArea.RimReturnPlaneSeparatorPassBound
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
# Repeated orbit estimates with one sign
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

/-- One choice of sign works on every positive repetition, since
the quadratic identifies opposite inputs after one step. -/
public lemma signed_value (h : o^2 = 1) (t : i < j)
    (u : critical i a ≠ 0) (m₀ : 0 < m) :
    (fun w ↦ o * relativeMap a i j w)^[m] 1 =
      o * (critical (i+m*(j-i)) a / critical i a) := by
  have E := relative_iterate u j m (critical i a)
  rw [div_self u,critical_split] at E
  rw [signed_power h t _ _ m₀,E]

public lemma signed_passes (h : o^2 = 1) (t : i < j) (u : critical i a ≠ 0)
    (p : 0 < R) (v : 0 < M)
    (g : ∀ z ∈ ball (1:ℂ) R, ‖relativeMap a i j z‖ ≤ M)
    (n : 0 < N) (w : dist (o*(critical j a / critical i a)) 1 ≤ d)
    (e : ‖deriv ((quad a)^[j-i]) (critical i a)‖ ≤ 1 + 1/(4*(N:ℝ)))
    (l : 2*(N:ℝ)*d < R/2) (y : 128*M*(N:ℝ)^2*d ≤ R^2) :
    ∀ m : ℕ, 0 < m → m ≤ N →
      dist (o*(critical (i+m*(j-i)) a / critical i a)) 1 ≤ 2*(m:ℝ)*d := by
  have A : AnalyticOnNhd ℂ (relativeMap a i j) (ball (1:ℂ) R) := by
    intro z _
    have E : AnalyticAt ℂ (fun b ↦ critical i a * b) z :=
      analyticAt_const.fun_mul analyticAt_id
    exact ((iterate_entire a (j-i) _ (mem_univ _)).comp E).div analyticAt_const u
  have B₀ : AnalyticOnNhd ℂ (fun w ↦ o * relativeMap a i j w) (ball (1:ℂ) R) :=
    fun z γ ↦ analyticAt_const.mul (A z γ)
  intro m m₀ m₁
  rw [← signed_value h t u m₀]
  apply pass_bound p v n (dist_nonneg.trans w) B₀ _ _ _ l y _ m₁
  · intro z γ
    rw [norm_mul,unit_sign h,one_mul]
    exact g z γ
  · rwa [relative_at_one t.le]
  rw [deriv_const_mul _ ((A _ (mem_ball_self p)).differentiableAt),relative_center u,
    norm_mul,unit_sign h,one_mul]
  exact e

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
