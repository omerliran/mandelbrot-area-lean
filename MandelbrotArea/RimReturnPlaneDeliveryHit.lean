module

public import MandelbrotArea.RimReturnPlaneDeliveryTime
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
# New positions on the long controlled segments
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
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo
variable {u₀ : ℕ} {σ₀ : ι → ℕ}

/-- These long segments give genuine new positions outside the prefix
in every prescribed neighborhood of the repeated visit. -/
public theorem hit (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (a : 0 < α)
    (i : Isolated (Reach.clear (L:Filter ι) c κ₀) x)
    (m : Tendsto (fun v ↦ Moment.point c (κ₀ v) (ν₀ v)) (L:Filter ι) (𝓝 x))
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (ν₀ v) (σ₀ v) T η ε ∧
      κ₀ v+1 ≤ (u₀+1)*(κ₀ v+1-ν₀ v))
    (p : 0 < R) :
    ∃ τ₁ : ι → ℕ, ∃ y ∈ Reach.clear (L:Filter ι) c κ₀, long (L:Filter ι) κ₀ τ₁ ∧
      segment (L:Filter ι) c κ₀ τ₁ ⊆ limitTube (L:Filter ι) c κ₀ σ₀ α ∧
      y ∈ segment (L:Filter ι) c κ₀ τ₁ ∧ 0 < dist y x ∧ dist y x < R ∧
      Tendsto (fun v ↦ Moment.point c (κ₀ v) (τ₁ v)) (L:Filter ι) (𝓝 y) := by
  obtain ⟨_,r,q,F⟩ := i
  let u := min r (R/2)
  have U : 0 < u := lt_min q (half_pos p)
  obtain ⟨d,τ₁,P,G,H,J⟩ := Delivery.extend s b t e a (half_pos U) w
  let f := fun v ↦ Moment.point c (κ₀ v) (τ₁ v)
  let K := closedBall x u \ ball x (d/2)
  have E : K ∈ L.map f := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [H,Metric.tendsto_nhds.mp m _ (lt_min (half_pos U) (half_pos P))] with v j h
    have Z := (dist_triangle (f v) (Moment.point c (κ₀ v) (ν₀ v)) x).trans
      (add_le_add j.2.1 h.le)
    have Y := j.1.trans_le ((dist_triangle_right (f v) _ x).trans
      (add_le_add le_rfl h.le))
    refine ⟨mem_closedBall.mpr ?_,fun l ↦ ?_⟩
    · linarith only [Z,min_le_left (u/2) (d/2)]
    · have Q : dist (f v) x < d/2 := mem_ball.mp l
      linarith only [Y,Q,min_le_right (u/2) (d/2)]
  obtain ⟨y,h,M⟩ := ((isCompact_closedBall x u).diff isOpen_ball).ultrafilter_le_nhds' _ E
  rw [Ultrafilter.coe_map] at M
  have g : Tendsto f (L:Filter ι) (𝓝 y) := M
  have A : 0 < dist y x := (half_pos P).trans_le (not_lt.mp (mt mem_ball.mpr h.2))
  have a₀ := mem_closedBall.mp h.1
  refine ⟨τ₁,y,F y (closedBall_subset_closedBall (min_le_left _ _) h.1) (dist_pos.mp A),
    G,J,?_,A,(a₀.trans (min_le_right _ _)).trans_lt (half_lt_self p),g⟩
  intro ε q
  filter_upwards [Metric.tendsto_nhds.mp g _ q] with v l
  exact ⟨τ₁ v,le_rfl,l.le⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
