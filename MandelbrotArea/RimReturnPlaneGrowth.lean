module

public import MandelbrotArea.RimReturnPlaneOmit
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
# Large disks under an entire function with a critical point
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
public lemma second (g : AnalyticOnNhd ℂ f univ) (d : deriv f 0 = 0)
    (e : f a = 0) (q : ‖a‖ < r) (h : ∀ z ∈ ball (0:ℂ) r, ‖f z - f 0‖ ≤ M) :
    ‖f 0‖*r^2 ≤ 2*M*‖a‖^2 := by
  have r₀ := (norm_nonneg _).trans_lt q
  have u : MapsTo f (ball 0 r) (closedBall (f 0) M) :=
    fun z m ↦ mem_closedBall.mpr (by rw [dist_eq_norm];exact h _ m)
  have b (z) (k : z ∈ ball (0:ℂ) r) : ‖dslope f 0 z‖ ≤ M/r :=
    Complex.norm_dslope_le_div_of_mapsTo_ball
      (fun x _ ↦ (g _ (mem_univ x)).differentiableAt.differentiableWithinAt) u k
  have n : MapsTo (dslope f 0) (ball 0 r) (closedBall (dslope f 0 0) (2*M/r)) := by
    intro z m
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (b z m) (b 0 (mem_ball_self r₀))).trans_eq
      (by ring))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun x _ ↦ (g _ (mem_univ x)).dslope.differentiableAt.differentiableWithinAt) n
    (mem_ball_zero_iff.mpr q)
  rw [dslope_same,d,dist_zero_right,dist_zero_right,div_div,← sq] at k
  have t := congrArg norm (sub_smul_dslope f 0 a)
  rw [e,sub_zero,zero_sub,norm_neg,norm_smul] at t
  rw [← t]
  have w := mul_le_mul_of_nonneg_left k (norm_nonneg a)
  calc
    _ ≤ ‖a‖*(2*M/r^2*‖a‖)*r^2 := mul_le_mul_of_nonneg_right w (sq_nonneg _)
    _ = _ := by field_simp

/-- If the image misses a point on each of two circles, its
oscillation has an upper bound linear in the initial radius. -/
public lemma linear (g : AnalyticOnNhd ℂ f univ) (p : 0 < r) (q : ‖f 0‖ ≤ r)
    (j : ‖a‖ = 4*r) (k : ‖b‖ = 8*r)
    (m : ∀ z ∈ ball (0:ℂ) (2*r), f z ≠ a ∧ f z ≠ b) :
    ∀ z ∈ ball (0:ℂ) r, ‖f z-f 0‖ ≤ (12*|Punctures.cost 2 2|+5)*r := by
  have d : a ≠ b := by
    intro h
    rw [h] at j
    linarith only [j,k,p]
  have l : ‖f 0-a‖ ≤ 5*r := by linarith only [q,j,norm_sub_le (f 0) a]
  have o : ‖f 0-a‖ ≤ 2*‖b-a‖ := by
    linarith only [l,norm_sub_norm_le b a,j,k,p]
  intro z t
  have u := two p d (g.mono (subset_univ _)) m (mem_closedBall_self p.le)
    (ball_subset_closedBall t) (by norm_num) o
  have w : ‖b-a‖ ≤ 12*r := by linarith only [norm_sub_le b a,j,k]
  have z₀ := u.trans (mul_le_mul (le_abs_self _) w (norm_nonneg _) (abs_nonneg _))
  have v := dist_triangle_right (f z) (f 0) a
  simp only [dist_eq_norm] at v
  linarith only [v,l,z₀]

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
