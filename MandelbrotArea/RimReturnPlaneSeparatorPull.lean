module

public import MandelbrotArea.RimReturnPlaneSeparatorBuffer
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
# Lifting the orbit through the quadratic map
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

public lemma separate (c x y : ℂ) :
    dist (quad c x) (quad c y) = ‖x+y‖ * ‖x-y‖ := by
  rw [dist_eq_norm,quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]

public lemma root_near (c y x : ℂ) :
    ∃ w, quad c w = y ∧ dist w x ^ 2 ≤ dist y (quad c x) := by
  obtain ⟨v,r⟩ := Ramified.root c y
  rw [← r,separate]
  rcases le_total ‖v-x‖ ‖v+x‖ with h|h
  · refine ⟨v,rfl,?_⟩
    rw [dist_eq_norm,pow_two]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨-v,by simp [quad],?_⟩
  rw [dist_eq_norm,show -v-x = -(v+x) by ring,norm_neg,pow_two]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

public lemma root_distance (c x : ℂ) : dist (quad c x) c = ‖x‖^2 := by
  rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]

public lemma commute (c x : ℂ) (n : ℕ) :
    quad c ((quad c)^[n] x) = (quad c)^[n] (quad c x) :=
  (iterate_succ_apply' (quad c) n x).symm.trans (iterate_succ_apply (quad c) n x)

public lemma root_repels (p : 0 < dist z c) (v : quad c w = z)
    (H : (quad c)^[n] z = z) (h : 1 ≤ ‖mulAt c z n‖) :
    1 ≤ ‖mulAt c w n‖ := by
  have H₀ : ‖(quad c)^[n] w‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← root_distance c,commute,v,H,← root_distance c,v]
  have H₁ : 0 < 2 * ‖w‖ := by
    rw [← v,root_distance] at p
    have h₀ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm (sq_pos_iff.mp p))
    positivity
  have D : mulAt c w (n+1) = mulAt c (quad c w) n * (2*w) :=
    (state c w (n+1)).2.unique ((state c (quad c w) n).2.comp w (quad_deriv c w))
  rw [mulAt_step,v,point] at D
  have A := congrArg norm D
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_two,H₀,mul_comm ‖mulAt c z n‖] at A
  rwa [mul_left_cancel₀ H₁.ne' A]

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
