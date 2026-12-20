module

public import MandelbrotArea.RimReturnPlaneBridgeCuts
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
# Changing the base point on a compact part of the source disk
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- Cost of displacing the test point within a fixed compact part
of the source. -/
public lemma change_cost (p : ‖w‖ ≤ τ) (l : τ < 1) (q : ‖v‖ < 1) :
    Univalent.Punctured.loss v ≤
      (8/(1-τ))^2*Univalent.Punctured.loss (mobius w v) := by
  have a := p.trans_lt l
  have b := norm_mobius_lt_one a q
  have y : ‖1-(starRingEnd ℂ) w*v‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,RCLike.norm_conj]
    nlinarith only [a,q,norm_nonneg w]
  have h : 1-τ ≤ Flow.room w := by
    unfold Flow.room
    nlinarith only [p,a,norm_nonneg w]
  have k : 1-‖v‖ ≤ Flow.room v := by
    unfold Flow.room
    nlinarith only [q,norm_nonneg v]
  have d := Flow.defect a q
  have j : Flow.gap w v ≤ 2 * (1-‖mobius w v‖) := by
    unfold Flow.gap Flow.room
    nlinarith only [sq_nonneg (1-‖mobius w v‖)]
  have t : 1-‖v‖ ≤ 8/(1-τ)*(1-‖mobius w v‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [l])]
    have u := mul_le_mul h k (by linarith only [q]) (by linarith only [l,h])
    have z := mul_le_mul j (pow_le_pow_left₀ (norm_nonneg _) y 2) (sq_nonneg _)
      (by linarith only [b])
    linarith only [d,u,z]
  unfold Univalent.Punctured.loss
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sub_nonneg.mpr q.le) t _

/-- All compact parts of a contact disk stay away from the critical
value. Only one nearby omitted point is needed. -/
public lemma shifted_away (p : 0 < α) (h : 1/2 ≤ τ) (l : τ < 1) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ {c z w u : ℂ} {g : ℂ → ℂ},
      Univalent.Sheet g → α^2*‖u‖^2 ≤ dist (g 0) c →
      z ∉ g '' Renorm.disk → A*dist z c < ‖u‖^2 →
      ‖w‖ ≤ τ → δ*‖u‖^2 < dist (g w) c := by
  have U : 0 ≤ τ := by linarith only [h]
  have P := stretch_pos U l
  let δ := α^2/(2*(1+stretch τ))
  have d : 0 < δ := by unfold δ; positivity
  refine ⟨δ,1/δ,d,by positivity,?_⟩
  intro c z w u g G a Y e m
  have b : dist z c < δ*‖u‖^2 := by
    rwa [one_div,inv_mul_lt_iff₀ d] at e
  have J := (G.opposite Y (m.trans_lt l)).trans
    (mul_le_mul_of_nonneg_right (stretch_mono (norm_nonneg _) m l) dist_nonneg)
  have x : 2*(1+stretch τ)*δ = α^2 := by unfold δ; field_simp
  by_contra! t
  linarith only [a,b,t,J,congrArg (fun y : ℝ ↦ y*‖u‖^2) x,
    dist_triangle (g 0) z c,mul_le_mul_of_nonneg_left (dist_triangle_right (g w) z c) P.le,
    mul_le_mul_of_nonneg_left b.le P.le,mul_le_mul_of_nonneg_left t P.le,
    mul_nonneg d.le (sq_nonneg ‖u‖)]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
