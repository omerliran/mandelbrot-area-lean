module

public import MandelbrotArea.RimReturnPlaneExchangePeak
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
# Valuation of the two disks at a boundary maximum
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
@[expose] public def spot (x : ℂ) (h₀ : ℝ) := ball x (h₀/10000)

public lemma spot_subset (a : 0 < h₀) (b : dist y x ≤ h₀/2) :
    spot y h₀ ⊆ ball x (3*h₀/4) := by
  intro z m
  exact mem_ball.mpr ((dist_triangle z y x).trans_lt
    (by linarith only [a,b,show dist z y < h₀/10000 from mem_ball.mp m]))

namespace Peak
variable (H₁ : Peak F o x R h₀)
include H₁

public lemma larger (a : z ∈ spot x h₀) : 9999*‖F x‖ ≤ 10000*‖F z‖ := by
  have b : 0 < h₀ := H₁.pos
  have v : dist z x < h₀/10000 := mem_ball.mp a
  have p := H₁.variation (mem_ball.mpr (by linarith only [v,b] : dist z x < h₀)) H₁.centre
  rw [dist_comm (F z)] at p
  apply le_of_mul_le_mul_left _ b
  linarith only [p,mul_le_mul_of_nonneg_left v.le (norm_nonneg (F x)),
    mul_le_mul_of_nonneg_left (norm_sub_norm_le (F x) (F z)) b.le,
    mul_nonneg b.le (norm_nonneg (F x)),
    congrArg (fun t : ℝ ↦ h₀*t) (dist_eq_norm (F x) (F z))]

public lemma smaller (d : dist y o + h₀/2 = dist x o) (a : z ∈ spot y h₀) :
    10000*‖F z‖ ≤ 9993*‖F x‖ := by
  have p := H₁.pos
  have u : (1024+2/5)*h₀ ≤ R-dist z o := by
    linarith only [d,H₁.scale,dist_triangle z y o,p,show dist z y < h₀/10000 from mem_ball.mp a]
  have m : z ∈ closedBall o R := mem_closedBall.mpr (by linarith only [u,p])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  linarith only [H₁.high z m,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) u 2) (norm_nonneg (F z)),
    mul_nonneg (sq_nonneg h₀) (norm_nonneg (F x))]

public lemma flat (i : MapsTo g V (ball x h₀))
    (d : ∀ z ∈ V, ∀ w ∈ V, 100000*dist (g z) (g w) ≤ h₀)
    (t : ∀ z ∈ V, ∀ w ∈ V, 100000*‖deriv g z‖^2 ≤ 100001*‖deriv g w‖^2) :
    Flat F g V := by
  intro z a w b
  have p := H₁.pos
  have m := H₁.variation (i a) (i b)
  have j : 100000*‖F (g z)‖ ≤ 100001*‖F (g w)‖ := by
    apply le_of_mul_le_mul_left _ p
    linarith only [m,mul_le_mul_of_nonneg_left (d z a w b) (norm_nonneg (F x)),
      mul_le_mul_of_nonneg_left (norm_sub_norm_le (F (g z)) (F (g w))) p.le,
      congrArg (fun r : ℝ ↦ h₀*r) (dist_eq_norm (F (g z)) (F (g w))),
      mul_le_mul_of_nonneg_left (H₁.floor (i b)) p.le,
      mul_nonneg p.le (norm_nonneg (F (g w)))]
  unfold density
  linarith only [mul_le_mul_of_nonneg_right (t z a w b) (norm_nonneg (F (g z))),
    mul_le_mul_of_nonneg_left j (sq_nonneg ‖deriv g w‖),
    mul_nonneg (sq_nonneg ‖deriv g w‖) (norm_nonneg (F (g w)))]

end Peak

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
