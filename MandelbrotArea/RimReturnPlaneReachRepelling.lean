module

public import MandelbrotArea.RimReturnPlaneReachPeak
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
# Expansion removes the local orbit test at a collision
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
namespace Reach

open Duo
variable {σ₀ : ι → ℕ}

/-- Supply a fixed radius punctured disk near x for every wall starting
on a certain compact set. -/
@[expose] public def filled (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (x : ℂ) :=
  ∃ K ⊆ clear l c κ₀, IsCompact K ∧ ∃ r : ℝ, 0 < r ∧
    ∀ {S W}, Wall l c κ₀ S W → K ⊆ S →
      ∀ z : ℂ, 0 < dist z x → dist z x ≤ r → z ∈ W

public theorem repelling (s : InfiniteReturns c) (a : Isolated (clear l c κ₀) x)
    (p : ∀ᶠ i in l, σ₀ i ≤ κ₀ i)
    (u : Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x))
    (g : LocalReturn U x G R)
    (f : TendstoLocallyUniformlyOn
      (fun i ↦ Revisit.lagMap c (κ₀ i) (ν₀ i) (σ₀ i)) G l (ball 0 R))
    (h : 1 < ‖deriv G 0‖) : filled l c κ₀ x := by
  have d := g.analytic 0 (mem_ball_self g.pos)
  obtain ⟨ε,b,v⟩ := expands d g.fixes h
  obtain ⟨_,r,y,j⟩ := a
  let t := min r (min ε R)
  have w : 0 < t := lt_min y (lt_min b g.pos)
  obtain ⟨δ,i,H⟩ := Metric.continuousAt_iff.mp d.continuousAt _ w
  let D := min t δ
  have m : 0 < D := lt_min w i
  have q₀ : ∀ z : ℂ, 0 < dist z x → dist z x ≤ t → z ∈ clear l c κ₀ :=
    fun z b h ↦ j z (mem_closedBall.mpr (h.trans (min_le_left _ _))) (dist_pos.mp b)
  refine ⟨collar x t D,fun z q ↦ q₀ z
    (m.trans_le (le_of_not_gt (fun e ↦ q.2 (mem_ball.mpr e)))) (mem_closedBall.mp q.1),
    collar_compact _ _ _,t,w,?_⟩
  intro S W e k
  apply filled_if e.opened (k.trans e.inside) (min_le_left _ _)
  intro z a₀ z₀ z₁
  have Z := z₁.trans_le (min_le_left t δ)
  have c₀ := (lt_min_iff.mp Z).2
  have G₀ : z-x ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr (by rw [← dist_eq_norm];exact (lt_min_iff.mp c₀).2)
  refine ⟨G (z-x)+x,e.lag s (q₀ z z₀ Z.le) a₀ p u (regular f g.analytic isOpen_ball G₀),
    ?_,?_⟩
  · rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_right]
    exact v _ (by rwa [← dist_eq_norm]) (by rw [← dist_eq_norm];exact (lt_min_iff.mp c₀).1)
  have z₂ : dist (z-x) 0 < δ := by
    rw [dist_zero_right,← dist_eq_norm]
    exact (lt_min_iff.mp z₁).2
  have A := H z₂
  rw [g.fixes,dist_zero_right] at A
  rw [dist_eq_norm,add_sub_cancel_right]
  exact A.le

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
