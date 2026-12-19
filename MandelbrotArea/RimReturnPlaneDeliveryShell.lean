module

public import MandelbrotArea.RimReturnPlaneDeliveryFlow
public import MandelbrotArea.RimReturnPlaneDeliveryTube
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
# One circle controls every intermediate image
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

/-- A circle in the seed suffices for the whole neighborhood of one
isolated excluded position. Only eventual shielding is needed. -/
public theorem shell (s : InfiniteReturns c) (b : 1 ≤ B)
    (v : ∀ᶠ i in l, Shielded c (κ₀ i) B)
    (h : Isolated (Reach.clear l c κ₀) x) :
    ∃ r : ℝ, 0 < r ∧ sphere x r ⊆ Reach.clear l c κ₀ ∧
      ∀ {S W}, Flow l c κ₀ S W → sphere x r ⊆ S → closedBall x (r/2) \ {x} ⊆ W := by
  obtain ⟨R,η,N,y,_,a⟩ := isolated_count s b h
  obtain ⟨_,d,p,H⟩ := h
  let r := min d R
  have u := lt_min p y
  have j : ∀ z ∈ closedBall x r, z ≠ x → z ∈ Reach.clear l c κ₀ :=
    fun _ m ↦ H _ (closedBall_subset_closedBall (min_le_left _ _) m)
  have t : ∀ᶠ i in l, (visits c (κ₀ i) (κ₀ i) x r).card ≤ N := by
    filter_upwards [a,v] with i q e
    refine le_trans (Finset.card_le_card ?_) (q e).1
    intro n w
    obtain ⟨l,m⟩ := mem_visits.mp w
    exact mem_visits.mpr ⟨l,m.trans (min_le_right _ _)⟩
  refine ⟨r,u,fun _ m ↦ j _ (sphere_subset_closedBall m)
    (dist_pos.mp (u.trans_eq (mem_sphere.mp m).symm)),?_⟩
  intro S W w e z m
  exact w.disks x r N u e t ⟨closedBall_subset_ball (half_lt_self u) m.1,
    j _ (closedBall_subset_closedBall (half_le_self u.le) m.1) m.2⟩

/-- With just one circle in the seed, all clear limiting intermediate
images of an entire critical-value disk lie in the same regular set. -/
public theorem control (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (v : ∀ᶠ i in l, Shielded c (κ₀ i) B ∧ ν₀ i ≤ κ₀ i ∧ η ≤ ‖dyn c (ν₀ i+1)‖ ∧
      ‖Moment.point c (κ₀ i) (ν₀ i)‖ ≤ T)
    (H : Tendsto (fun i ↦ Moment.point c (κ₀ i) (ν₀ i)) l (𝓝 x))
    (i : Isolated (Reach.clear l c κ₀) x) :
    ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ sphere x r ⊆ Reach.clear l c κ₀ ∧
      ∀ {S W}, Flow l c κ₀ S W → sphere x r ⊆ S →
        limitTube l c κ₀ ν₀ α ∩ Reach.clear l c κ₀ ⊆ W := by
  obtain ⟨r,u,a,F⟩ := shell s b (v.mono fun _ q ↦ q.1) i
  obtain ⟨α,g,G⟩ := transport s b t e (half_pos u)
  exact ⟨r,α,u,g,a,fun w m _ q ↦ w.back ⟨Reach.more (F w m) (G v H q),q.2⟩⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
