module

public import MandelbrotArea.RimReturnPlaneMassFloor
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform upper bounds inside an isolated cluster of roots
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

/-- The upper bound is absolute. The normalized source radius
and the size of the critical value may vary independently. -/
public theorem circle_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {h : ℕ} {R : ℝ},
      0 < R → dist c x = R →
      (∀ i ≤ h, ‖critical h c‖ ≤ ‖critical i c‖) →
      (∀ z, (quad c)^[h] z = 0 → dist z x < R/4 ∨ 2*R < dist z x) →
      0 < ‖critical h c‖ →
      ∀ z ∈ ball x R, ‖(quad c)^[h] z‖ ≤ C*‖critical h c‖ := by
  obtain ⟨C,o,F⟩ := PhaseHull.transfer 2 (show (0:ℝ) < 1/16 by norm_num)
    (show (0:ℝ) < 256 by norm_num) 1
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro c x h R p e m H u z v
  let f : ℂ → ℂ := (quad c)^[h]
  let t := Real.sqrt R
  have a : 0 < t := Real.sqrt_pos.mpr p
  have b : t^2 = R := Real.sq_sqrt p.le
  let g := fun y ↦ (t:ℂ)*f y/critical h c
  have D : AnalyticOnNhd ℂ f univ := iterate_entire c h
  have G : AnalyticOnNhd ℂ g univ :=
    fun y l ↦ (analyticAt_const.mul (D y l)).div_const
  have E (y) : ‖g y‖ = t*‖f y‖/‖critical h c‖ := by
    unfold g
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le]
  have J : ‖g c‖ ≤ 1*t := by
    rw [E,show f c = critical h c from (critical_eq h c).symm,mul_div_cancel_right₀ _ u.ne',one_mul]
  have L : sphere x R ⊆ closedBall c (2*t^2) := by
    intro w q
    rw [mem_closedBall,b]
    linarith only [mem_sphere.mp q,dist_triangle_right w c x,e]
  have N (w) (i : w ∈ sphere x R) (y) (j : y ∈ ball w (2*(1/16*t^2))) :
      t < 256*‖g y‖ := by
    rw [E,← mul_div_assoc,lt_div_iff₀ u]
    have Z : ‖critical h c‖ < 256*‖f y‖ :=
      circle_floor p e m H u i (by simpa only [b,show 2*(1/16*R) = R/8 by ring] using j)
    linarith only [mul_lt_mul_of_pos_left Z a]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((show Differentiable ℂ f from fun y ↦ (D _ (mem_univ y)).differentiableAt).diffContOnCl) ?_ (subset_closure v)
  intro w i
  have Q := F a (isPreconnected_sphere (by simp) x R) (mem_sphere.mpr e)
    (frontier_ball_subset_sphere i) L G N J
  rw [E,div_le_iff₀ u] at Q
  exact (show ‖f w‖ ≤ C*‖critical h c‖ from
    le_of_mul_le_mul_left (by linarith only [Q]) a).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) u.le)

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
