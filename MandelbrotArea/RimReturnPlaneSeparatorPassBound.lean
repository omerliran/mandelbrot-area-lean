module

public import MandelbrotArea.RimReturnPlaneMotionSchwarz
public import MandelbrotArea.RimReturnPlaneSeparatorLagPhase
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
# Linear accumulation of errors at a nearly neutral return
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

namespace GuardedLag

/-- If the possible excess of the slope over one is at most 1/(2N)
on the relevant disk, then the first N errors grow at most linearly. -/
public lemma small_steps (n : 0 < N) (u : 0 ≤ d)
    (g : dist (f c) c ≤ d)
    (a : AnalyticOnNhd ℂ f (closedBall c (2*(N:ℝ)*d)))
    (e : ∀ z ∈ closedBall c (2*(N:ℝ)*d), ‖deriv f z‖ ≤ 1 + 1/(2*(N:ℝ))) :
    ∀ i ≤ N, dist (f^[i] c) c ≤ 2*(i:ℝ)*d := by
  have r : 0 < (N:ℝ) := by exact_mod_cast n
  have v : 0 < 2*(N:ℝ) := by positivity
  have p : 0 ≤ 2*(N:ℝ)*d := by positivity
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have l := Nat.le_of_succ_le h
    have y := ih l
    have L : dist (f^[i] c) c ≤ 2*(N:ℝ)*d :=
      y.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by norm_num)) u)
    have w := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z m ↦ (a z m).differentiableAt) e (convex_closedBall _ _)
      (mem_closedBall_self p) (mem_closedBall.mpr L)
    rw [← dist_eq_norm,← dist_eq_norm] at w
    have E : 1/(2*(N:ℝ)) * dist (f^[i] c) c ≤ d := by
      rw [one_div,inv_mul_le_iff₀ v]
      exact L
    rw [iterate_succ_apply',Nat.cast_succ]
    linarith only [w,y,E,g,dist_triangle (f (f^[i] c)) (f c) c]

/-- A number of passes growing as the reciprocal square root of
the first error is allowed, subject to a bound on the first slope. -/
public theorem pass_bound (p : 0 < R) (v : 0 < M) (n : 0 < N) (u : 0 ≤ d)
    (a : AnalyticOnNhd ℂ f (ball c R)) (g : ∀ z ∈ ball c R, ‖f z‖ ≤ M)
    (w : dist (f c) c ≤ d) (e : ‖deriv f c‖ ≤ 1 + 1/(4*(N:ℝ)))
    (l : 2*(N:ℝ)*d < R/2) (h : 128*M*(N:ℝ)^2*d ≤ R^2) :
    ∀ i ≤ N, dist (f^[i] c) c ≤ 2*(i:ℝ)*d := by
  have r : 0 < (N:ℝ) := by exact_mod_cast n
  have D : 2*(N:ℝ)*d < R := by linarith only [l,p]
  apply small_steps n u w (a.mono (closedBall_subset_ball D))
  intro z H
  have W := scaled_slope p a g (closedBall_subset_ball l H)
  have P : 16*M/R*(dist z c/R) ≤ 1/(4*(N:ℝ)) := by
    field_simp
    linarith only [h,mul_le_mul_of_nonneg_left (mem_closedBall.mp H)
      (show 0 ≤ M*(N:ℝ) by positivity)]
  have A := W.trans P
  rw [dist_eq_norm] at A
  have F : 1/(2*(N:ℝ)) = 2*(1/(4*(N:ℝ))) := by field_simp; norm_num
  linarith only [A,e,F,norm_sub_norm_le (deriv f z) (deriv f c)]

end GuardedLag

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
