module

public import MandelbrotArea.RimReturnPlanePunctureSuppress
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
# No isolated finite value can occur on the boundary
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
/-- If all finite boundary values over an open set lie in a single
closed countable set, then none of them can occur. -/
public theorem no_pair (p : SheetMap f U) (o : IsOpen O) (u : Fills U)
    (e : E.Countable) (k : IsClosed E)
    (l : ∀ x ∈ O, x ∉ U → ∀ y, Pair U f x y → y ∈ E) :
    ∀ x ∈ O, x ∉ U → ∀ y, ¬Pair U f x y := by
  let S := {y | ∃ x ∈ O, x ∉ U ∧ Pair U f x y}
  have m : S ⊆ E := by
    rintro y ⟨x,h,n,g⟩
    exact l _ h n _ g
  intro x₀ h₀ n₀ y₀ t
  obtain ⟨y,⟨x,h,n,c⟩,r,t,b⟩ := scattered e k m ⟨y₀,x₀,h₀,n₀,t⟩
  let φ (z : ℂ) := if dist z y < r then z-y else 0
  have g : ∀ᶠ z in 𝓝 x, z ∈ U → AnalyticAt ℂ φ (f z) := by
    have I : ∀ w ∈ sphere y r, ¬Pair U f x w := by
      intro w m e
      exact (dist_pos.mp ((mem_sphere.mp m).symm ▸ t))
        (b w ⟨x,h,n,e⟩ (mem_sphere.mp m).le)
    filter_upwards [Pair.avoid (isCompact_sphere _ _) I] with z j k
    rcases lt_or_gt_of_ne (mt mem_sphere.mpr (j k)) with l|l
    · apply (analyticAt_id.sub (analyticAt_const (v:=y))).congr
      filter_upwards [(continuous_id.dist (continuous_const (y:=y))).continuousAt.eventually
        (gt_mem_nhds l)] with w s
      exact (ite_eq_left s).symm
    · apply (analyticAt_const (v:=(0:ℂ))).congr
      filter_upwards [(continuous_id.dist (continuous_const (y:=y))).continuousAt.eventually
        (lt_mem_nhds l)] with w s
      exact (ite_eq_right (not_lt.mpr (le_of_lt s))).symm
  have M : ∀ᶠ z in 𝓝 x, z ∈ U → φ (f z) = 0 := by
    apply p.suppress o u n h g
    intro w j d ε e
    have A : ∀ v ∈ closedBall y r \ ball y ε, ¬Pair U f w v := by
      intro v m l
      exact m.2 ((b v ⟨w,d,j,l⟩ (mem_closedBall.mp m.1)).symm ▸ mem_ball_self e)
    filter_upwards [Pair.avoid ((isCompact_closedBall _ _).diff isOpen_ball) A] with z l i
    dsimp only [φ]
    split
    next P =>
      rw [← dist_eq_norm]
      by_contra Z
      exact l i ⟨mem_closedBall.mpr P.le,mt mem_ball.mp Z⟩
    next => rwa [norm_zero]
  obtain ⟨z,j,V,R⟩ := c.hit
    (show {z | ∀ᶠ w in 𝓝 z, w ∈ U → φ (f w) = 0} ∈ 𝓝 x from
      eventually_eventually_nhds.mpr M) (ball_mem_nhds _ t)
  apply p.constant (a:=y)
  apply p.hol.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const p.connected j
  filter_upwards [V,p.op.mem_nhds j,(p.hol _ j).continuousAt (isOpen_ball.mem_nhds R)]
    with w v i a
  exact sub_eq_zero.mp (by simpa [φ,mem_ball.mp a] using v i)

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
