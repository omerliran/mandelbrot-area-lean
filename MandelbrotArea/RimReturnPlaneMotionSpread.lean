module

public import MandelbrotArea.RimReturnPlaneMotionStretch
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
# Expansion on a fixed fraction of a univalence disk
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
public theorem stretch_of_injective (p : 0 < R) (q : 0 < δ)
    (u : 1+2*δ ≤ ‖deriv f x‖) (v : ‖deriv f x‖ ≤ M)
    (h : AnalyticOnNhd ℂ f (ball x R)) (i₀ : InjOn f (ball x R)) :
    Stretch f x (δ/(48*M)*R) (1+δ) (2*M) := by
  have m : 0 < M := by linarith only [q,u,v]
  have j : δ/(48*M) ≤ (1:ℝ)/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [q,u,v]
  have s : ball x (δ/(48*M)*R) ⊆ ball x (R/16) :=
    ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_right j p.le])
  have w : ball x (R/16) ⊆ ball x R := ball_subset_ball (by linarith only [p])
  have F : MapsTo (deriv f) (ball x (R/16)) (closedBall (deriv f x) (3*M)) := by
    intro z a
    have K := (physical_growth h i₀ (show 8*dist z x < R by
      linarith only [p,mem_ball.mp a])).2
    rw [mem_closedBall,dist_eq_norm]
    linarith only [K,v,norm_sub_le (deriv f z) (deriv f x)]
  apply stretch_of_slope (by positivity) (by linarith only [q]) (h.mono (s.trans w))
    (a:=deriv f x) (δ:=δ) (by linarith only [u]) (by linarith only [u,v,q])
  intro z a
  have H := Complex.dist_le_div_mul_dist_of_mapsTo_ball (h.deriv.differentiableOn.mono w)
    F (s a)
  rw [← dist_eq_norm]
  apply H.trans
  have N := mem_ball.mp a
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at N
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [N]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
