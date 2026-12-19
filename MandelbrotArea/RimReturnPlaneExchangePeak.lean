module

public import MandelbrotArea.RimReturnPlaneExchangeBudget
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
# Holomorphic variation near a maximum weighted by squared boundary distance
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
/-- h₀ is 1/1024 of the distance to the boundary. -/
public structure Peak (F : ℂ → ℂ) (o x : ℂ) (R h₀ : ℝ) : Prop where
  ana : AnalyticOnNhd ℂ F (closedBall o R)
  pos : 0 < h₀
  scale : R - dist x o = 1024*h₀
  high : ∀ z ∈ closedBall o R, (R - dist z o)^2*‖F z‖ ≤ (1024*h₀)^2*‖F x‖

namespace Peak
variable (H₁ : Peak F o x R h₀)
include H₁

public lemma room : ball x (512*h₀) ⊆ closedBall o R := by
  intro z v
  exact mem_closedBall.mpr ((dist_triangle z x o).trans
    (by linarith only [mem_ball.mp v,H₁.scale,H₁.pos]))

public lemma small : ball x h₀ ⊆ closedBall o R :=
  (ball_subset_ball (by linarith only [H₁.pos] : h₀ ≤ 512*h₀)).trans H₁.room

public lemma upper (d : dist z x < 512*h₀) : ‖F z‖ ≤ 4*‖F x‖ := by
  have j : 512*h₀ ≤ R - dist z o := by
    linarith only [d,H₁.scale,dist_triangle z x o]
  have u := H₁.pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 512*h₀ by positivity))
  linarith only [H₁.high z (H₁.room (mem_ball.mpr d)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j 2) (norm_nonneg (F z))]

public lemma variation (a : z ∈ ball x h₀) (b : w ∈ ball x h₀) :
    32*h₀*dist (F z) (F w) ≤ ‖F x‖*dist z w := by
  have j : ∀ y ∈ ball w (256*h₀), dist y x < 512*h₀ := by
    intro y p
    linarith only [dist_triangle y w x,mem_ball.mp p,mem_ball.mp b,H₁.pos]
  have u : MapsTo F (ball w (256*h₀)) (closedBall (F w) (8*‖F x‖)) := by
    intro y p
    rw [mem_closedBall,dist_eq_norm]
    linarith only [norm_sub_le (F y) (F w),H₁.upper (j y p),
      H₁.upper (z:=w) (by linarith only [mem_ball.mp b,H₁.pos])]
  have v : z ∈ ball w (256*h₀) := mem_ball.mpr
    (by linarith only [mem_ball.mp a,mem_ball.mp b,dist_triangle_right z w x,H₁.pos])
  have y := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (H₁.ana.differentiableOn.mono (fun _ p ↦ H₁.room (mem_ball.mpr (j _ p)))) u v
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [H₁.pos] : 0 < 256*h₀)] at y
  linarith only [y]

public lemma centre : x ∈ ball x h₀ := mem_ball_self H₁.pos

public lemma floor (a : z ∈ ball x h₀) : ‖F x‖ ≤ 2*‖F z‖ := by
  have b : 0 < h₀ := H₁.pos
  apply le_of_mul_le_mul_left _ b
  linarith only [H₁.variation H₁.centre a,dist_comm x z ▸
    (show ‖F x‖*dist z x ≤ ‖F x‖*h₀ from
      mul_le_mul_of_nonneg_left (mem_ball.mp a).le (norm_nonneg _)),
    mul_le_mul_of_nonneg_left (norm_sub_norm_le (F x) (F z)) b.le,
    mul_nonneg b.le (norm_nonneg (F x)),mul_nonneg b.le (norm_nonneg (F z)),
    congrArg (fun t : ℝ ↦ h₀*t) (dist_eq_norm (F x) (F z))]

end Peak

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
