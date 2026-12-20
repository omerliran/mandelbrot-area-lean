module

public import MandelbrotArea.RimReturnPlaneLagPowers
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
# A vacant annulus for every fixed amount of extra clearance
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

/-- All critical values met by a disk with an isolated limiting center
are already met by any smaller fixed disk about the moving endpoint.
A lower bound on the clearance through the chosen time suffices. -/
public theorem annulus (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Fine l c κ₀ B T η) (w : ∀ z ∈ closedBall x (2*R),
      z ≠ x → z ∈ Reach.clear l c κ₀)
    (p : 0 < R) (q : 0 < d) (a : 0 < A)
    (v : Tendsto (fun i ↦ Moment.point c (κ₀ i) (J₁ i)) l (𝓝 x)) :
    ∀ᶠ i in l, ∀ n, ClearDisk c n (‖critical (κ₀ i) c‖^2/A) →
      ∀ j ≤ n, critical j c ∈ ball (critical (J₁ i) c) (‖critical (κ₀ i) c‖*R) →
        critical j c ∈ ball (critical (J₁ i) c) (‖critical (κ₀ i) c‖*d) := by
  let W := closedBall x (2*R) \ ball x (d/2)
  have m : IsCompact W := (isCompact_closedBall _ _).diff isOpen_ball
  have g : W ⊆ Reach.clear l c κ₀ := fun z z₀ ↦
    w _ z₀.1 (fun u ↦ z₀.2 (u.symm ▸ mem_ball_self (half_pos q)))
  filter_upwards [compact_after s b t e h m g A,
    v.eventually (ball_mem_nhds x (lt_min p (half_pos q)))] with i Z P n H j J M
  have u := norm_pos_iff.mpr (s.no_center (κ₀ i))
  have Y (r : ℝ) : critical j c ∈ ball (critical (J₁ i) c) (‖critical (κ₀ i) c‖*r) ↔
      dist (Moment.point c (κ₀ i) j) (Moment.point c (κ₀ i) (J₁ i)) < r := by
    rw [mem_ball,Moment.point,Moment.point,scale_dist,div_lt_iff₀ u,mul_comm r]
  have L := (Y _).mp M
  have V := mem_ball.mp P
  have F : dist (Moment.point c (κ₀ i) j) x < d/2 := by
    by_contra f
    have K : Moment.point c (κ₀ i) j ∈ W := by
      refine ⟨mem_closedBall.mpr ?_,fun k ↦ f (mem_ball.mp k)⟩
      exact (dist_triangle _ (Moment.point c (κ₀ i) (J₁ i)) _).trans
        (by linarith only [L,V.trans_le (min_le_left _ _)])
    obtain ⟨j,_,l,z,o,Z⟩ := Z _ K
    apply H.avoids _ (l.trans J) z _ o
    rw [mem_ball,lt_div_iff₀ a,mul_comm]
    exact Z
  apply (Y _).mpr
  exact (dist_triangle_right _ _ x).trans_lt
    (by linarith only [F,V.trans_le (min_le_right _ _)])

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
