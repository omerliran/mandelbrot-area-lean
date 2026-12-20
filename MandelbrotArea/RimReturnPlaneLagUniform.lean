module

public import MandelbrotArea.RimReturnPlaneLagRescale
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
# Testing the derivative using finitely many powers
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

/-- Only finitely many powers are needed to test the derivative and
a lower bound on the displacement. -/
public lemma affine_finite (p : 0 < α) (d : 0 < δ) (o : 0 < ε) :
    ∃ θ : ℝ, ∃ N : ℕ, 0 < θ ∧ θ ≤ 1 ∧
    ∀ {f : ℂ → ℂ} {a : ℂ}, ‖f 0‖ ≤ T → ‖a‖ ≤ 1+θ → 1 ≤ (1+θ)*‖a‖ →
      (∀ w : ℂ, 16*θ*‖w‖ < α → α*‖f w-(f 0+a*w)‖ ≤ 256*θ*‖w‖^2) →
      (∀ j : ℕ, 0 < j → j ≤ N → ∃ w : ℂ, ‖w‖ ≤ 1 ∧ δ < dist (f^[j] w) w) →
      dist a 1 < ε ∧ δ/2 ≤ ‖f 0‖ := by
  by_contra! v
  let E : ℕ → ℝ := fun n ↦ 1/((n:ℝ)+1)
  have y (n : ℕ) : E n ≤ 1 := by
    unfold E; rw [div_le_iff₀ (by positivity)]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  choose U A b r s H J Q using fun n ↦ v (E n) n (by unfold E; positivity) (y n)
  let L := Ultrafilter.of (atTop:Filter ℕ)
  obtain ⟨x,w⟩ := Univalent.cluster L (fun n ↦ U n 0) b
  obtain ⟨a,k⟩ := Univalent.cluster L A (fun n ↦ (r n).trans (show 1+E n ≤ 2 by
    linarith only [y n]))
  have e : Tendsto E (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have g := e.const_add 1
  rw [add_zero] at g
  have R : ‖a‖ = 1 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' k.norm g r) ?_
    simpa using ge_of_tendsto' (g.mul k.norm) s
  obtain ⟨u,B⟩ := affine_limit (Y:=U) L p d e k w R (Eventually.of_forall H)
    (fun j h ↦ ((eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)).mono
      fun n m ↦ J n j h m)
  subst a
  have M : ‖x‖ ≤ δ/2 :=
    le_of_tendsto w.norm ((k.eventually (ball_mem_nhds _ o)).mono
      fun n g ↦ (Q n (mem_ball.mp g)).le)
  linarith only [B,M,d]

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
