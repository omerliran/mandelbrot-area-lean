module

public import MandelbrotArea.RimReturnPlanePivotTest
public import MandelbrotArea.SurgeryRootFloorCancellation
public import MandelbrotArea.SurgeryRootFloorSignedChange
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

import Mathlib.Analysis.Complex.Liouville
/-!
# Extending a small displacement through an annulus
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

namespace Clear
namespace Still
open Revisit Pivot

/-- An annular interpolation bound for entire critical orbit differences. -/
public lemma annulus {M : ℝ} {h : ℂ → ℂ} (hd : Differentiable ℂ h) {a w : ℂ}
    {r R : ℝ} (hr : 0 < r) (hw : r < dist w a) (hR : dist w a < R)
    (j : ℕ) (outer : ∀ z ∈ closedBall a R, ‖h z‖ ≤ M)
    (inner : ∀ z ∈ closedBall a r, ‖h z‖ ≤ M / R^j * r^j) :
    ‖h w‖ ≤ M * (dist w a / R)^j := by
  let U := ball a R ∩ (closedBall a r)ᶜ
  let g : ℂ → ℂ := fun z ↦ h z / (z-a)^j
  have pos : 0 < R := (hr.trans hw).trans hR
  have gd : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    have out : closure U ⊆ (ball a r)ᶜ :=
      isOpen_ball.isClosed_compl.closure_subset_iff.mpr fun _ hx h ↦ hx.2 (ball_subset_closedBall h)
    intro z hz
    have ne : z ≠ a := by
      rintro rfl
      exact out hz (mem_ball_self hr)
    exact ((hd z).div (((differentiableAt_id.sub_const a).pow j))
      (pow_ne_zero _ (sub_ne_zero.mpr ne))).differentiableWithinAt
  have bd (z) (hz : z ∈ frontier U) : ‖g z‖ ≤ M / R^j := by
    unfold g
    rw [norm_div, norm_pow, ← dist_eq_norm]
    rcases frontier_inter_subset _ _ hz with h | h
    · have he := mem_sphere.mp (frontier_ball_subset_sphere h.1)
      rw [he]
      exact div_le_div_of_nonneg_right (outer z (mem_closedBall.mpr he.le)) (by positivity)
    · have he := h.2
      rw [frontier_compl] at he
      have e := mem_sphere.mp (frontier_closedBall_subset_sphere he)
      rw [e, div_le_iff₀ (by positivity : 0 < r^j)]
      exact inner z (mem_closedBall.mpr e.le)
  have hu : w ∈ U := ⟨mem_ball.mpr hR, fun h ↦ hw.not_ge (mem_closedBall.mp h)⟩
  have b := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_left) gd bd (subset_closure hu)
  unfold g at b
  rw [norm_div, norm_pow, ← dist_eq_norm, div_le_iff₀ (pow_pos (hr.trans hw) _)] at b
  rw [div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact b
end Still
end Clear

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
