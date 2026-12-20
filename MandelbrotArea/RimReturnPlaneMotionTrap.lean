module

public import MandelbrotArea.RimReturnPlaneMotionZeroes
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
# A contraction excludes nearby precritical points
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
/-- A contraction near a nearly fixed mark cannot have a nearby
point landing on zero in any number of steps. The trapping radius
is uniform over this bounded analytic family. -/
public theorem trap_radius (p : 0 < r) (q : 0 < M) (u : 0 < δ) (v : δ < 1) :
    ∃ d t : ℝ, 0 < d ∧ 0 < t ∧ ∀ {f : ℂ → ℂ} {n : ℕ},
      AnalyticOnNhd ℂ f (ball 1 r) → (∀ x ∈ ball (1:ℂ) r, ‖f x‖ ≤ M) →
      dist (f 1) 1 ≤ t → (∃ x ∈ closedBall (1:ℂ) d, f^[n] x = 0) →
      1-δ < ‖deriv f 1‖ := by
  let A := 16*M/r
  have a : 0 < A := by unfold A; positivity
  let d := min (min (r/4) (1/2)) (δ/2/A*r)
  have D : 0 < d := by unfold d; positivity
  have h : d < r/2 := lt_of_le_of_lt ((min_le_left ..).trans (min_le_left ..))
    (by linarith only [p] : r/4 < r/2)
  have J : d ≤ 1/2 := (min_le_left ..).trans (min_le_right ..)
  have l : A*(d/r) ≤ δ/2 := by
    rw [← le_div_iff₀' a,div_le_iff₀ p]
    exact min_le_right ..
  refine ⟨d,δ/2*d,D,by positivity,?_⟩
  rintro f n H G e ⟨z,Z,Y⟩
  by_contra! V
  have S : closedBall (1:ℂ) d ⊆ ball 1 r := closedBall_subset_ball (by linarith only [p,h])
  have U (x : ℂ) (m : x ∈ closedBall (1:ℂ) d) : ‖deriv f x‖ ≤ 1-δ/2 := by
    have X := scaled_slope p H G (closedBall_subset_ball h m)
    have W : dist (deriv f x) (deriv f 1) ≤ δ/2 :=
      X.trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mem_closedBall.mp m) p.le) a.le).trans l)
    rw [dist_eq_norm] at W
    linarith only [W,V,norm_sub_norm_le (deriv f x) (deriv f 1)]
  have P : MapsTo f (closedBall 1 d) (closedBall 1 d) := by
    intro x m
    have X := (convex_closedBall (1:ℂ) d).norm_image_sub_le_of_norm_deriv_le
      (fun y b ↦ (H y (S b)).differentiableAt) U (mem_closedBall_self D.le) m
    rw [← dist_eq_norm,← dist_eq_norm] at X
    apply mem_closedBall.mpr
    linarith only [dist_triangle (f x) (f 1) 1,X,e,
      mul_le_mul_of_nonneg_left (mem_closedBall.mp m) (by linarith only [v] : 0 ≤ 1-δ/2)]
  have N := mem_closedBall.mp (P.iterate n Z)
  rw [Y,dist_zero_left,norm_one] at N
  linarith only [J,N]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
