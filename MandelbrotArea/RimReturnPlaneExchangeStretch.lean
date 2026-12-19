module

public import MandelbrotArea.RimReturnPlaneExchangeLift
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
# Distortion at a small fraction of the inverse radius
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
namespace Lift
variable (h₁ : Lift c g w n d)
include h₁

public lemma spread (h : 16*dist z w < d) :
    d*dist (deriv g z) (deriv g w) ≤ 48*‖deriv g w‖*dist z w := by
  have s : ball w (d/16) ⊆ ball w d := ball_subset_ball (by linarith only [h₁.radius])
  have m : MapsTo (deriv g) (ball w (d/16)) (closedBall (deriv g w) (3*‖deriv g w‖)) := by
    intro y u
    rw [mem_closedBall,dist_eq_norm]
    have l := (physical_growth h₁.ana h₁.inj
      (show 8*dist y w < d by linarith only [mem_ball.mp u,h₁.radius])).2
    linarith only [norm_sub_le (deriv g y) (deriv g w),l]
  have f := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (h₁.ana.deriv.differentiableOn.mono s) m (mem_ball.mpr
      (show dist z w < d/16 by linarith only [h]))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [h₁.radius] : 0 < d/16)] at f
  linarith only [f]

public lemma near (h : 10^9*dist z w < d) :
    10^7*|‖deriv g z‖-‖deriv g w‖| ≤ ‖deriv g w‖ := by
  have j := h₁.spread (z:=z) (by linarith only [h,h₁.radius])
  apply le_of_mul_le_mul_left _ h₁.radius
  linarith only [j,mul_le_mul_of_nonneg_right h.le (norm_nonneg (deriv g w)),
    mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (deriv g z) (deriv g w)) h₁.radius.le,
    congrArg (fun t : ℝ ↦ d*t) (dist_eq_norm (deriv g z) (deriv g w)),
    mul_nonneg h₁.radius.le (norm_nonneg (deriv g w))]

public lemma distortion (h : 10^9*dist z w < d) (k₀ : 10^9*dist y w < d) :
    100000*‖deriv g z‖^2 ≤ 100001*‖deriv g y‖^2 := by
  have f : 1000000*‖deriv g z‖ ≤ 1000001*‖deriv g y‖ := by
    linarith only [h₁.near h,h₁.near k₀,le_abs_self (‖deriv g z‖-‖deriv g w‖),
      neg_le_abs (‖deriv g y‖-‖deriv g w‖),norm_nonneg (deriv g w)]
  have j := pow_le_pow_left₀ (by positivity) f 2
  linarith only [j,sq_nonneg ‖deriv g y‖]

end Lift

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
