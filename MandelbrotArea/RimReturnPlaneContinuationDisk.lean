module

public import MandelbrotArea.RimReturnPlaneContinuationSpread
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
# Transfer of an identity limit between neighboring centers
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
open Reach
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public lemma spread_disk (L : Ultrafilter ι) (s : InfiniteReturns c)
    (p : 0 < r) (h : 0 < d) (a : 0 < A)
    (k : ∀ᶠ i in (L:Filter ι), let u := critical (κ₀ i) c
                              Lift c (G₀ i) (u*x) (τ₁ i) (‖u‖*d) ∧
                              Avoid c u (G₀ i (u*x)) (τ₁ i) A)
    (m : ∀ z ∈ ball x r, Tendsto (fun i ↦ G₀ i (critical (κ₀ i) c*z)/critical (κ₀ i) c)
      (L:Filter ι) (𝓝 z)) (j : y ∈ ball x (d/32)) :
    IdentityAt (L:Filter ι) c κ₀ τ₁ y := by
  let Y := fun i z ↦ G₀ i (critical (κ₀ i) c*z)/critical (κ₀ i) c
  have r₁ : 0 < d/16 := by positivity
  have B : BoundedOn (L:Filter ι) Y (ball x (d/16)) := by
    refine ⟨2*(‖x‖+1),?_⟩
    have V := (m x (mem_ball_self p)).norm.eventually (gt_mem_nhds
      (show ‖x‖ < ‖x‖+1 by linarith))
    filter_upwards [k,V] with i g v z l
    let u := critical (κ₀ i) c
    have t := norm_pos_iff.mpr (show u ≠ 0 from s.no_center _)
    have e := (near g.1 (z:=u*z) (by
      rw [dilate,mul_left_comm]
      exact mul_lt_mul_of_pos_left (by linarith [mem_ball.mp l]) t)).2
    change ‖G₀ i (u*z)/u‖ ≤ _
    change ‖G₀ i (u*x)/u‖ < _ at v
    rw [norm_div,div_lt_iff₀ t] at v
    rw [norm_div,div_le_iff₀ t]
    linarith only [e,v]
  have E : ∀ᶠ i in (L:Filter ι), AnalyticOnNhd ℂ (Y i) (ball x (d/16)) := by
    filter_upwards [k] with i g z l
    have e := expand (s.no_center (κ₀ i)) (ball_subset_ball
      (show d/16 ≤ d by linarith) l)
    exact ((g.1.ana _ e).comp (analyticAt_const.mul analyticAt_id)).div_const
  have T := spread_limit L p r₁ B E m
  have U := mem_ball.mp j
  refine ⟨d/32,A/2,by positivity,by positivity,G₀,?_,fun z v ↦
    T _ (ball_subset_ball' (by linarith : d/32 + dist y x ≤ d/16) v)⟩
  filter_upwards [k] with i g
  have t := norm_pos_iff.mpr (s.no_center (κ₀ i))
  refine ⟨recenter g.1 (mul_pos t (by positivity)) ?_,avoid_near g.1 g.2 ?_⟩
  · rw [dilate,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) t.le
  rw [dilate,mul_left_comm]
  exact mul_lt_mul_of_pos_left (by linarith) t

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
