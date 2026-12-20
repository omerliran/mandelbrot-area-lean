module

public import MandelbrotArea.RimReturnPlaneMotionSchwarz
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
# Controlling the local derivative in the parameter and the starting point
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
/-- A bounded family on a product of disks. -/
public structure LocalFamily (F : ℂ → ℂ → ℂ) (c x : ℂ) (R r M : ℝ) : Prop where
  radius : 0 < R
  width : 0 < r
  top : 0 < M
  slices : ∀ a ∈ ball c R, AnalyticOnNhd ℂ (F a) (ball x r)
  parameter : ∀ z ∈ ball x r, AnalyticOnNhd ℂ (fun a ↦ F a z) (ball c R)
  bound : ∀ a ∈ ball c R, ∀ z ∈ ball x r, ‖F a z‖ ≤ M

variable {Φ : ℂ → ℂ → ℂ}

public theorem LocalFamily.slope (h : LocalFamily Φ c x R r M)
    (u : a ∈ ball c R) (v : z ∈ ball x (r/2)) :
    dist (deriv (Φ a) z) (deriv (Φ c) x) ≤
      16*M/r*(dist z x/r) + 8*M/r*(dist a c/R) := by
  have V := mem_ball_self (x:=c) h.radius
  have H := h.slices a u
  have G := h.slices c V
  have A : AnalyticOnNhd ℂ (fun y ↦ Φ a y - Φ c y) (ball x r) := H.fun_sub G
  have B (y) (t : y ∈ ball x r) : ‖Φ a y - Φ c y‖ ≤ 2*M*(dist a c/R) := by
    rw [← dist_eq_norm]
    exact scaled_change h.radius (h.parameter y t) (fun b k ↦ h.bound b k y t) u
  have X := mem_ball_self (x:=x) h.width
  have T := half_derivative h.width A B (mem_closedBall_self (half_pos h.width).le)
  rw [((H _ X).differentiableAt.hasDerivAt.fun_sub
    (G _ X).differentiableAt.hasDerivAt).deriv,← dist_eq_norm] at T
  apply (dist_triangle _ (deriv (Φ a) x) _).trans
  exact add_le_add (scaled_slope h.width H (h.bound a u) v) (T.trans_eq (by ring))

public lemma LocalFamily.initial (h : LocalFamily Φ c x R r M) :
    ‖deriv (Φ c) x‖ ≤ 4*M/r :=
  half_derivative h.width (h.slices _ (mem_ball_self h.radius))
    (h.bound _ (mem_ball_self h.radius)) (mem_closedBall_self (half_pos h.width).le)

public lemma LocalFamily.drift (h : LocalFamily Φ c x R r M)
    (u : a ∈ ball c R) (v : z ∈ ball x r) :
    dist (Φ a z) (Φ c z) ≤ 2*M*(dist a c/R) :=
  scaled_change h.radius (h.parameter z v) (fun b k ↦ h.bound b k z v) u

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
