module

public import MandelbrotArea.RimReturnPlaneMotionSlow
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
# Uniform closeness under parameter motion of a marked preimage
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
/-- When a preimage starts close to the marked visit, a uniform
fraction of the parameter disk keeps the same relative accuracy
up to a factor of two. -/
public theorem retain (p : 0 < θ) (q : θ ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∀ {c x : ℂ} {n i k : ℕ} {R : ℝ} {Y : ℂ → ℂ},
      0 < R → Schottky.clear c R (n+1) → 0 < k → i+k ≤ n → Pull c R k Y →
      dist (Y c) (critical i c) ≤ θ/2*‖critical i c‖ →
      dist x c ≤ d*R → dist (Y x / critical i x) 1 ≤ θ := by
  let K := Punctures.cost 2 2
  have H : 1 ≤ K := Punctures.cost_one (by norm_num) _
  have A := one_pos.trans_le H
  let d := min (1/4) (θ/(8*K))
  have U : d ≤ 1/4 := min_le_left ..
  refine ⟨d,lt_min (by norm_num) (by positivity),U,?_⟩
  intro c x n i k R Y r h u v e b₀ y
  have X : x ∈ ball c (R/2) := mem_ball.mpr (by
    linarith only [r,y,mul_le_mul_of_nonneg_right U r.le])
  have V : ball c (R/2) ⊆ ball c R := ball_subset_ball (by linarith only [r])
  let F (z : ℂ) := Y z / critical i z
  have W (z) (m : z ∈ ball c (R/2)) := h z (V m) i (by omega)
  have J : AnalyticOnNhd ℂ F (ball c (R/2)) :=
    fun z m ↦ (e.ana _ (V m)).div ((critical_entire i).analyticAt z) (W z m)
  have I : ‖Y c‖ ≤ 2*‖critical i c‖ := by
    have G := dist_triangle (Y c) (critical i c) 0
    rw [dist_zero_right,dist_zero_right] at G
    linarith only [G,b₀,norm_nonneg (critical i c),
      mul_le_mul_of_nonneg_right q (norm_nonneg (critical i c))]
  have Z (z) (m : z ∈ ball c (R/2)) : ‖F z‖ ≤ K := by
    unfold F
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (W z m))]
    exact (compare_target r h u v e (ball_subset_closedBall m) (by norm_num : (1:ℝ) ≤ 2)).lower I
  have G : MapsTo F (ball c (R/2)) (closedBall (F c) (2*K)) := by
    intro z m
    apply mem_closedBall.mpr
    exact (dist_le_norm_add_norm _ _).trans (by
      linarith only [Z z m,Z c (mem_ball_self (half_pos r))])
  have N := Complex.dist_le_div_mul_dist_of_mapsTo_ball J.differentiableOn G X
  have B₁ : dist (F x) (F c) ≤ θ/2 := by
    apply N.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have T : 8*K*d ≤ θ := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
    linarith only [mul_le_mul_of_nonneg_left y A.le,mul_le_mul_of_nonneg_right T r.le]
  have M := W c (mem_ball_self (half_pos r))
  have L : dist (F c) 1 ≤ θ/2 := by
    have F₀ := scale_dist (critical i c) (Y c) (critical i c)
    rw [div_self M] at F₀
    exact F₀.trans_le ((div_le_iff₀ (norm_pos_iff.mpr M)).mpr b₀)
  exact (dist_triangle (F x) (F c) 1).trans (by linarith only [B₁,L])

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
