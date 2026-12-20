module

public import MandelbrotArea.RimReturnPlaneSeparatorRootGrowth
public import MandelbrotArea.RimReturnPlaneSeparatorDelay
public import MandelbrotArea.RimReturnPlaneSeparatorBoth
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
# A derivative lower bound for changes in distance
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

/-- A quantitative delay, with no separate root exclusion hypothesis. -/
public theorem weak_window (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < α) (q : α < 1)
    (n₁ : 2*(1+α)^2 < (N:ℝ)*(1-α)^2) (K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k : ℕ in atTop, ∀ {i m : ℕ}, Shielded c k B →
      i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
      m ≤ k+1 → ‖dyn c (i+1)‖*((4:ℝ)^m*‖critical k c‖)^N ≤ K →
      α*proximity c k ≤ proximity c (i+m) := by
  have t₀ := one_pos.trans_le t
  obtain ⟨θ,o,F⟩ := expensive_trace s f b t p q one_pos n₁ ((T+1)^N*K)
  refine ⟨θ,o,?_⟩
  filter_upwards [F] with k G
  intro i m y I W E M₀ D
  apply distance_lower
  intro a z n h H
  by_cases L : n ≤ k
  · exact gap_clear c k a (ball_subset_ball
      (mul_le_of_le_one_left (proximity_pos s.exceptional_mem.2 _).le q.le) z)
      n (Nat.lt_succ_of_le L) H
  have e : 0 < n-i := by omega
  obtain ⟨x,X,R,C⟩ := G y I W E e (by omega) (ball_subset_closedBall z)
    (by rwa [Nat.add_sub_of_le (by omega : i ≤ n)])
  rw [dist_eq_norm] at R
  have A : ‖x‖ ≤ (T+1)*‖critical k c‖ := by
    linarith only [norm_sub_norm_le x (critical i c),R,W]
  have U : ‖mulAt c x (n-i)‖ ≤ (T+1)*(4^m*‖critical k c‖) := by
    apply (root_growth s e X).trans
    rw [mul_comm (4^m),← mul_assoc]
    exact mul_le_mul A (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  apply C.not_ge
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) U N) (norm_nonneg _)).trans
  rw [mul_pow (T+1),mul_left_comm]
  exact mul_le_mul_of_nonneg_left D (by positivity)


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
