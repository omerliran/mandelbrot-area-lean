module

public import MandelbrotArea.RimReturnPlaneMotionDense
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
# Uniform expansion on a disk from a derivative estimate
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
/-- A lower expansion factor throughout a disk, including the pointwise
bounds needed to control the derivative of a composition. -/
public structure Stretch (f : ℂ → ℂ) (x : ℂ) (r L M : ℝ) : Prop where
  factor : 1 < L
  radius : 0 < r
  regular : AnalyticOnNhd ℂ f (ball x r)
  slope : ∀ z ∈ ball x r, L ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ M
  growth : ∀ z ∈ ball x r, ∀ w ∈ ball x r, L*dist z w ≤ dist (f z) (f w)

public theorem stretch_of_slope (p : 0 < r) (t : 1 < L)
    (h : AnalyticOnNhd ℂ f (ball x r)) (u : L+δ ≤ ‖a‖) (v : ‖a‖+δ ≤ M)
    (b₀ : ∀ z ∈ ball x r, ‖deriv f z-a‖ ≤ δ) : Stretch f x r L M := by
  refine ⟨t,p,h,?_,?_⟩
  · intro z m
    have Z := abs_norm_sub_norm_le (deriv f z) a
    constructor
    · linarith only [Z,neg_le_abs (‖deriv f z‖-‖a‖),u,b₀ z m]
    · linarith only [Z,le_abs_self (‖deriv f z‖-‖a‖),v,b₀ z m]
  intro z m w q
  let G (y : ℂ) := f y-a*y
  have j (y) (e : y ∈ ball x r) : HasDerivAt G (deriv f y-a) y := by
    simpa using ((h y e).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' y).const_mul a))
  have H (y) (e : y ∈ ball x r) : ‖deriv G y‖ ≤ δ := by
    rw [(j y e).deriv]
    exact b₀ y e
  have E := (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun y e ↦ (j y e).differentiableAt) H q m
  rw [show G z-G w = f z-f w-a*(z-w) by unfold G; ring] at E
  have J := norm_sub_norm_le (a*(z-w)) (f z-f w)
  rw [norm_sub_rev (a*(z-w)),norm_mul] at J
  rw [dist_eq_norm,dist_eq_norm]
  linarith only [J,E,mul_le_mul_of_nonneg_right u (norm_nonneg (z-w))]

public lemma Stretch.injective (H : Stretch f x r L M) : InjOn f (ball x r) := by
  intro z v w m e
  have U := H.growth z v w m
  rw [e,dist_self] at U
  by_contra a
  exact (mul_pos (zero_lt_one.trans H.factor) (dist_pos.mpr a)).not_ge U

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
