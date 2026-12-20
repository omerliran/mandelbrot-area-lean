module

public import MandelbrotArea.RimReturnPlaneMotionNormal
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
# Scale invariant control from a uniform holomorphic bound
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
/-- Bounded holomorphic functions have bounded derivative on the
half disk, with the radius in the denominator. -/
public lemma half_derivative (p : 0 < R) (h : AnalyticOnNhd ℂ f (ball c R))
    (b₀ : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (q : x ∈ closedBall c (R/2)) :
    ‖deriv f x‖ ≤ 4*M/R := by
  have S : ball x (R/2) ⊆ ball c R :=
    ball_subset_ball' (by linarith only [mem_closedBall.mp q,dist_comm x c])
  have N : MapsTo f (ball x (R/2)) (closedBall (f x) (2*M)) := by
    intro z e
    rw [mem_closedBall]
    exact (dist_le_norm_add_norm _ _).trans (by
      linarith only [b₀ _ (S e),b₀ _ (S (mem_ball_self (half_pos p)))])
  apply (Complex.norm_deriv_le_div_of_mapsTo_ball
    (h.differentiableOn.mono S) N (half_pos p)).trans
  exact le_of_eq (by ring)

public lemma scaled_change (p : 0 < R) (h : AnalyticOnNhd ℂ f (ball c R))
    (b₀ : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (q : x ∈ ball c R) :
    dist (f x) (f c) ≤ 2*M*(dist x c/R) := by
  have A : MapsTo f (ball c R) (closedBall (f c) (2*M)) := by
    intro z e
    rw [mem_closedBall]
    exact (dist_le_norm_add_norm _ _).trans (by
      linarith only [b₀ _ e,b₀ _ (mem_ball_self p)])
  apply (Complex.dist_le_div_mul_dist_of_mapsTo_ball h.differentiableOn A q).trans
  exact le_of_eq (by ring)

public lemma scaled_slope (p : 0 < R) (h : AnalyticOnNhd ℂ f (ball c R))
    (b₀ : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (q : x ∈ ball c (R/2)) :
    dist (deriv f x) (deriv f c) ≤ 16*M/R*(dist x c/R) := by
  have U : ball c (R/2) ⊆ ball c R := ball_subset_ball (by linarith only [p])
  have W (z : ℂ) (g : z ∈ ball c (R/2)) :=
    half_derivative p h b₀ (ball_subset_closedBall g)
  apply (scaled_change (half_pos p) (h.deriv.mono U) W q).trans
  exact le_of_eq (by ring)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
