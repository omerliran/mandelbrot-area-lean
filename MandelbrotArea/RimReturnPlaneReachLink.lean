module

public import MandelbrotArea.RimReturnPlaneReachRepelling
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
# Carrying regularity between different punctures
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

/-- A punctured disk at y can be carried to arbitrary punctured disks at x
within the original prefix. The landing radius may vary with the source. -/
@[expose] public def links (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (y x : ℂ) :=
  ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, 0 < dist z y → dist z y ≤ d →
    z ∈ reaches l c κ₀ (closedBall x r \ {x})

public theorem filled.move (f : filled l c κ₀ x) (j : Isolated (clear l c κ₀) y)
    (g : links l c κ₀ y x) : filled l c κ₀ y := by
  obtain ⟨K,i,k,r,p,F⟩ := f
  obtain ⟨d,u,H⟩ := g r p
  obtain ⟨_,R,v,J⟩ := j
  let t := min R d
  have w : 0 < t := lt_min v u
  have A : ∀ z : ℂ, 0 < dist z y → dist z y ≤ t → z ∈ clear l c κ₀ :=
    fun z e h ↦ J z (mem_closedBall.mpr (h.trans (min_le_left _ _))) (dist_pos.mp e)
  have B₀ : collar y t t ⊆ clear l c κ₀ := by
    intro z h
    exact A z (w.trans_le (le_of_not_gt fun q ↦ h.2 (mem_ball.mpr q))) (mem_closedBall.mp h.1)
  refine ⟨K ∪ collar y t t,union_subset i B₀,k.union (collar_compact _ _ _),t,w,?_⟩
  intro S W a b
  have m : closedBall x r \ {x} ⊆ W := fun z e ↦ F a (union_subset_iff.mp b).1 z
    (dist_pos.mpr e.2) (mem_closedBall.mp e.1)
  apply filled_if a.opened ((union_subset_iff.mp b).2.trans a.inside) le_rfl
  intro z e f j
  exact (a.avoids z (A z f j.le) e (more m (H z f
    (j.le.trans (min_le_right _ _))))).elim

public theorem shifted_reach (s : InfiniteReturns c) (p : 0 < d) (e : 0 < r)
    (v : ∀ᶠ i in l, ∀ w ∈ closedBall z r, ∃ n ≤ κ₀ i,
      d ≤ dist ((quad c)^[n] (critical (κ₀ i) c*w)/critical (κ₀ i) c) x ∧
      dist ((quad c)^[n] (critical (κ₀ i) c*w)/critical (κ₀ i) c) x ≤ R) :
    z ∈ reaches l c κ₀ (closedBall x R \ {x}) := by
  refine ⟨collar x R d,fun y a ↦ ⟨a.1,fun i ↦ a.2 (by simpa only [mem_singleton_iff.mp i] using mem_ball_self (x:=x) p)⟩,
    collar_compact _ _ _,r,e,?_⟩
  filter_upwards [v] with i h w m
  have j := s.no_center (κ₀ i)
  have a : w/critical (κ₀ i) c ∈ closedBall z r := by
    rw [mem_closedBall,Plane.shifted j,div_le_iff₀ (norm_pos_iff.mpr j),mul_comm r]
    exact mem_closedBall.mp m
  obtain ⟨n,l,p,q⟩ := h _ a
  rw [mul_div_cancel₀ _ j] at p q
  exact ⟨n,l,_,collar_mem p q,mul_div_cancel₀ _ j⟩

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
