module

public import MandelbrotArea.RimReturnPlaneSeparatorSegment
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
# A disk around a translated phase point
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

/-- An inverse disk prevents a bounded derivative from persisting
at a regular target on approach to the boundary. -/
public lemma segment_disk (s : InfiniteReturns c) (t : ∀ᶠ i in l, ν₀ i+1 ≤ κ₀ i)
    (e : 0 < ε) (b : 0 < K)
    (g : ∀ᶠ i in l, ∀ j ≤ κ₀ i, ε ≤ dist (critical j c/critical (κ₀ i) c) y)
    (m : z ∈ sheet l (segment c κ₀ ν₀ Z₁))
    (f₁ : Regular l (segment c κ₀ ν₀ Z₁) f z)
    (f₂ : Regular l (deriv ∘ segment c κ₀ ν₀ Z₁) (deriv f) z)
    (d : dist (f z) y < ε/2) (w : ‖deriv f z‖ < K) :
    ball z (ε/2/(4*K)) ⊆ sheet l (segment c κ₀ ν₀ Z₁) := by
  have V := f₁.comp (I:=id) (Z:=fun _ ↦ z) tendsto_id tendsto_const_nhds
  have J := f₂.comp (I:=id) (Z:=fun _ ↦ z) tendsto_id tendsto_const_nhds
  apply sheet_reach (convex_ball _ _).isPreconnected (mem_ball_self (by positivity)) m
  apply BoundedOn.inside _ isOpen_ball
  refine ⟨ε+‖y‖,?_⟩
  filter_upwards [g,t,(V.dist tendsto_const_nhds).eventually (gt_mem_nhds d),
    J.norm.eventually (gt_mem_nhds w)] with i G T P Q x l
  let F := segment c κ₀ ν₀ Z₁ i
  change dist (F z) y < ε/2 at P
  have R : ∀ j ≤ κ₀ i, ε/2 ≤ dist (critical j c/critical (κ₀ i) c) (F z) := by
    intro j r
    linarith only [G _ r,P,dist_triangle (critical j c/critical (κ₀ i) c) (F z) y]
  have Q₁ : ‖deriv (returns c κ₀ ν₀ i) (Z₁ i+z)‖ < K := by
    rw [← slope]
    exact Q
  have L : dist (F x) (F z) < ε/2 := by
    refine return_disk s (Nat.le_of_succ_le T) (half_pos e) b Q₁.le R ?_
    simpa only [mem_ball,dist_add_left] using l
  change ‖F x‖ ≤ _
  have A := dist_triangle (F x) y 0
  rw [dist_zero_right,dist_zero_right] at A
  linarith only [L,P,A,dist_triangle (F x) (F z) y]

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
