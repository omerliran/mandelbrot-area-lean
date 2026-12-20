module

public import MandelbrotArea.RimReturnPlaneMotionExpansion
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
# The parameter set for a finite orbit staying in one phase disk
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
/-- The closed parameter set where all the first n iterates stay
in the phase disk. -/
@[expose] public def confined (c x : ℂ) (R r : ℝ) (n : ℕ) (Y : ℕ → ℂ → ℂ) :=
  {a ∈ closedBall c R | ∀ i ≤ n, dist (Y i a) x ≤ r}

variable {Z₁ : ℕ → ℂ → ℂ}

public theorem confined_closed
    (h : ∀ i ≤ n, AnalyticOnNhd ℂ (Z₁ i) (closedBall c R)) :
    IsClosed (confined c x R r n Z₁) := by
  apply isClosed_of_closure_subset
  intro a g
  have j : a ∈ closedBall c R :=
    closure_minimal (show confined c x R r n Z₁ ⊆ closedBall c R from fun _ t ↦ t.1)
      isClosed_closedBall g
  refine ⟨j,?_⟩
  intro i l
  by_contra! k
  have E : ∀ᶠ y in 𝓝 a, r < dist (Z₁ i y) x :=
    ((h i l _ j).continuousAt.dist continuousAt_const).eventually (lt_mem_nhds k)
  obtain ⟨y,A,B⟩ := (mem_closure_iff_frequently.mp g).and_eventually E |>.exists
  exact B.not_ge (A.2 i l)

public lemma confined_interior
    (h : ∀ i ≤ n, AnalyticOnNhd ℂ (Z₁ i) (closedBall c R))
    (e : dist a c < R) (k : ∀ i ≤ n, dist (Z₁ i a) x < r) :
    a ∈ interior (confined c x R r n Z₁) := by
  have q := mem_ball.mpr e
  have F : ∀ᶠ y in 𝓝 a, ∀ i ∈ Iic n, dist (Z₁ i y) x < r := by
    rw [eventually_all_finite (finite_Iic n)]
    intro i t
    exact ((h i t _ (ball_subset_closedBall q)).continuousAt.dist continuousAt_const).eventually
      (gt_mem_nhds (k i t))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [F,isOpen_ball.mem_nhds q] with y f z
  exact ⟨ball_subset_closedBall z,fun i j ↦ (f i j).le⟩

public theorem interior_zero (h : Bornology.IsBounded S) (e : IsClosed S)
    (y : c ∈ S) (p : 0 < δ) (u : AnalyticOnNhd ℂ f S)
    (g : ‖f c‖ < δ) (b₀ : ∀ x ∈ frontier S, δ ≤ ‖f x‖) :
    ∃ a ∈ S, f a = 0 := by
  by_contra! z
  have T : ∀ x ∈ frontier S, ‖f⁻¹ x‖ ≤ δ⁻¹ := by
    intro x j
    rw [Pi.inv_apply,norm_inv]
    exact (inv_le_inv₀ (norm_pos_iff.mpr (z _ (e.closure_subset j.1))) p).mpr (b₀ x j)
  have H : AnalyticOnNhd ℂ f⁻¹ (closure S) := by
    rw [e.closure_eq]
    exact u.inv z
  have X := Complex.norm_le_of_forall_mem_frontier_norm_le h
    H.differentiableOn.diffContOnCl T (subset_closure y)
  rw [Pi.inv_apply,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (z _ y)) p] at X
  exact g.not_ge X

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
