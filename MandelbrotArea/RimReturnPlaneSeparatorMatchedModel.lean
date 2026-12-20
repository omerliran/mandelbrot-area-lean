module

public import MandelbrotArea.RimReturnPlaneSeparatorLagVariation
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
# Uniform rigidity of inverse derivative quotients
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

open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model model_analytic)
public theorem reciprocal (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < β) (q : β < 1) (u : 0 < δ) :
    ∀ᶠ v in l, ∀ a ∈ ball c (β*proximity c (κ₀ v)),
      ‖model (I₀ v) a / model (J₁ v) a‖ ≤ 1+δ := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt 2 (lt_add_of_pos_right (1:ℝ) u)
  have e : n ≠ 0 := by rintro rfl;norm_num at h
  filter_upwards [w.reverse s p q n] with v V a A
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) e).mp ((V _ A).trans h.le)

/-- Uniform constancy of the inverse ratio, with no choice of a
limiting angle and no passage to an ultrafilter. -/
public theorem inverse_flat (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      l (𝓝 1))
    (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∀ᶠ v in l, ∀ a ∈ closedBall c (α*proximity c (κ₀ v)),
      dist (model (I₀ v) c / model (J₁ v) c) (model (I₀ v) a / model (J₁ v) a) < ε := by
  obtain ⟨b,h,r⟩ := exists_between q
  let δ := (b-α)*ε/(4*α)
  have d := sub_pos.mpr h
  have t : 0 < δ := by unfold δ;positivity
  have D := w.neutral_power s Z 1
  simp only [pow_one] at D
  have X := D.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) t))
  filter_upwards [X,w.step,w.room _ (p.trans h) r 1,w.reciprocal s (p.trans h) r t]
    with v A G H V a o
  have hv := G.1
  rw [show I₀ v + 1*(J₁ v-I₀ v) = J₁ v by omega] at H
  have Y : AnalyticOnNhd ℂ (model (I₀ v)/model (J₁ v)) (ball c (b*proximity c (κ₀ v))) :=
    fun a y ↦ (model_analytic _ _).div (model_analytic _ _) (model_clear H y le_rfl)
  have e := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have Q := variation Y V (by positivity) (mul_lt_mul_of_pos_right h e) o
  simp only [Pi.div_apply] at Q
  change 1-δ < ‖model (I₀ v) c / model (J₁ v) c‖ at A
  apply lt_of_mul_lt_mul_left _ (mul_pos d e).le
  have E : 4*α*δ = (b-α)*ε := by unfold δ;field_simp
  linarith only [Q,congrArg (fun x ↦ x*proximity c (κ₀ v)) E,
    mul_lt_mul_of_pos_left A (mul_pos p e)]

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
