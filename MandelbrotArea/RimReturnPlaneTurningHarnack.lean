module

public import MandelbrotArea.RimReturnPlaneStillLocal
public import MandelbrotArea.RimReturnPlaneFlatExpansion
public import MandelbrotArea.RimReturnPlaneSeparatorLogTrade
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
# A small value forces either local smallness or a zero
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
namespace Turning
open Revisit Pivot Still

/-- A holomorphic function bounded by M in units of Y on a disk
cannot be tiny at the center yet large on the quarter disk, unless
it has a zero. Both scales are arbitrary. -/
public theorem small_quarter (m : 0 < M) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {R Y : ℝ} {F : ℂ → ℂ},
      0 < R → 0 < Y → AnalyticOnNhd ℂ F (ball c R) →
      (∀ z ∈ ball c R, ‖F z‖ ≤ M*Y) → ‖F c‖ ≤ η*Y →
      (∀ z ∈ ball c R, F z ≠ 0) →
      ∀ z ∈ closedBall c (R/4), ‖F z‖ ≤ ε*Y := by
  let A := 2+M/ε
  have b : 1 < A := by unfold A;linarith only [div_pos m e]
  let K := Real.exp (2*Real.log A*1)
  have p : 0 < K := Real.exp_pos _
  refine ⟨ε/K,div_pos e p,?_⟩
  intro c R Y F r t g h v n z Z
  by_contra! q
  have L := mem_closedBall.mp Z
  have D : ball z (R/2) ⊆ ball c R := ball_subset_ball' (by linarith only [r,L])
  have P : c ∈ ball z (R/2) := by rw [mem_ball,dist_comm];linarith only [r,L]
  have G : AnalyticOnNhd ℂ (fun w ↦ (F w)⁻¹) (ball z (R/2)) :=
    (g.mono D).inv fun _ a ↦ n _ (D a)
  have Q (w) (y : w ∈ ball z (R/2)) : 1 ≤ M*Y*‖(F w)⁻¹‖ := by
    rw [norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (n _ (D y))),one_mul]
    exact h _ (D y)
  have E : M*Y*‖(F z)⁻¹‖ ≤ A := by
    rw [norm_inv,← div_eq_mul_inv]
    apply le_trans _ (show M/ε ≤ A by unfold A; linarith only)
    rw [div_le_div_iff₀ ((mul_pos e t).trans q) e]
    linarith only [mul_lt_mul_of_pos_left q m]
  have H := Punctures.Contacts.harnack (T:=1) (half_pos r) (mul_pos m t) b
    G Q E P (by linarith only [L])
  have C := norm_pos_iff.mpr (n c (mem_ball_self r))
  rw [norm_inv,norm_inv,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ C ((mul_pos e t).trans q),one_mul] at H
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm] at v
  exact q.not_ge (H.trans v)
end Turning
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
