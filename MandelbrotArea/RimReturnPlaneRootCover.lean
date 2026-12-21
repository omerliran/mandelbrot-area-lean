module

public import MandelbrotArea.RimReturnPlaneRootReal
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
# Precise preimage disks and clearance near a root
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
open Rescaling.Span
namespace Twin

/-- A disk in the source of a physical inverse, in units of
the forward derivative. This requires no a priori bound on that derivative. -/
public lemma cover_disk (h : Lift c g w n d) (e : g w = z) (v : t ≤ d) :
    0 < ‖mulAt c z n‖ ∧
    ∀ x : ℂ, 4*‖mulAt c z n‖*dist x z < t → x ∈ g '' ball w t := by
  have a := h.chain (mem_ball_self h.radius)
  rw [e,(state c z n).2.deriv] at a
  change ‖mulAt c z n‖*‖deriv g w‖ = 1 at a
  have j : 0 < ‖mulAt c z n‖ :=
    pos_of_mul_pos_left (a.symm ▸ one_pos) (norm_nonneg _)
  refine ⟨j,?_⟩
  intro x q
  have b := ball_subset_ball (x:=w) v
  apply koebe_quarter' (h.ana.mono b) (h.inj.mono b)
  rw [mem_ball,e]
  apply lt_of_mul_lt_mul_left _ j.le
  linarith only [q,congrArg (t * ·) a]

/-- Transport the clearance to every orbit entering near a root. -/
public lemma near_zero (h : Lift c g 0 j (256*t)) (e : g 0 = x) (p : 0 < t)
    (a : Backward.Clear c x j R)
    (q : 4*‖mulAt c x j‖*dist y x < t) :
    ‖(quad c)^[j] y‖ < t ∧ g ((quad c)^[j] y) = y ∧ Backward.Clear c y j (R/2) := by
  obtain ⟨z,w,rfl⟩ := (cover_disk h e (by linarith)).2 y q
  rw [h.inv _ (ball_subset_ball (by linarith : t ≤ 256*t) w)]
  refine ⟨mem_ball_zero_iff.mp w,rfl,?_⟩
  intro i l
  have Y := (Continuation.near (h.suffix l) (show 16*dist z 0 < 256*t by
    linarith only [mem_ball.mp w,p])).1
  simp only [comp_apply,e] at Y
  linarith only [Y,a i l]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
