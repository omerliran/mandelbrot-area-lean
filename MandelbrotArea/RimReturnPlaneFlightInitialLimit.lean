module

public import MandelbrotArea.RimReturnPlaneFlightShells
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
# Controlling the missing prefix values in every later rescaling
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
/-- A finite-resolution test for the prefix of the orbit, through time k only. -/
@[expose] public def InitialNear (c : ℂ) (D : Set ℂ) (ε : ℝ) (k : ℕ) :=
  ∀ r : ℝ, ε ≤ r → 0 < r → ∀ j ≤ k, ‖critical j c/critical k c‖ ≤ 1/r →
    ∃ z ∉ D, dist (critical j c/critical k c) z ≤ r

public lemma InitialNear.relax (h : InitialNear c D ε k) (v : ε ≤ δ) : InitialNear c D δ k :=
  fun r m ↦ h r (v.trans m)

/-- The finite prefix at each scale eventually lies close to the missing set
of the limiting domain, locally uniformly in the plane. -/
public theorem initial_eventually (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (p : 0 < ε) :
    ∀ᶠ i in l, InitialNear c (domain l c κ₀ (fun i ↦ κ₀ i+1)) ε (κ₀ i) := by
  let D := domain l c κ₀ (fun i ↦ κ₀ i+1)
  let C := closedBall (0:ℂ) (1/ε) ∩ ⋂ z ∈ Dᶜ, {x : ℂ | ε ≤ dist x z}
  have k : IsCompact C := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun _ _ ↦ isClosed_le continuous_const
      (continuous_id.dist continuous_const))
  have j : C ⊆ D := by
    intro x v
    by_contra b
    have d : ε ≤ dist x x := mem_iInter₂.mp v.2 x b
    exact p.not_ge (by simpa using d)
  let U := fun x i δ ↦ separated c (κ₀ i) (κ₀ i+1) x δ
  have L (x : ℂ) (m : x ∈ C) :
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ y ∈ ball x r, ∀ δ : ℝ, δ ≤ r → U y i δ := by
    obtain ⟨r,o,h⟩ := j m
    refine ⟨r/2,half_pos o,?_⟩
    filter_upwards [h] with i g y e δ b
    exact g.shrink (by linarith only [mem_ball.mp e,b])
  obtain ⟨δ,a,G⟩ := uniform_compact k L
  filter_upwards [G] with i h r m _ n f u
  by_contra! H
  have v : critical n c/critical (κ₀ i) c ∈ C :=
    ⟨mem_closedBall_zero_iff.mpr (u.trans (one_div_le_one_div_of_le p m)),
      mem_iInter₂.mpr (fun z w ↦ m.trans (H z w).le)⟩
  have d := (h _ v).2 n (Nat.lt_succ_of_le f)
  rw [dist_self] at d
  exact a.not_ge d

public theorem initial_subset (h : IsOpen D) (o : (0:ℂ) ∉ D)
    (e : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, InitialNear c D r (κ₀ i)) :
    D ⊆ domain l c κ₀ (fun i ↦ κ₀ i+1) := by
  intro x m
  obtain ⟨R,w,b⟩ := Metric.isOpen_iff.mp h x m
  have v := norm_pos_iff.mpr (show x ≠ 0 from fun a ↦ o (a ▸ m))
  obtain ⟨r,p,u⟩ := exists_between (lt_min v (lt_min (half_pos w)
    (one_div_pos.mpr (show 0 < ‖x‖+R by positivity))))
  have a := u.trans_le (min_le_right _ _)
  have y := (le_one_div (show 0 < ‖x‖+R by positivity) p).mpr (a.le.trans (min_le_right _ _))
  have t := a.trans_le (min_le_left _ _)
  refine ⟨r,p,?_⟩
  filter_upwards [e _ p] with i g
  refine ⟨u.le.trans (min_le_left _ _),?_⟩
  intro j n
  by_contra! z
  have C := dist_triangle (critical j c/critical (κ₀ i) c) x 0
  rw [dist_zero_right,dist_zero_right] at C
  obtain ⟨v₀,H,F⟩ := g r le_rfl p j (Nat.le_of_lt_succ n) (by linarith only [C,z,t,w,y])
  exact H (b (mem_ball.mpr (by
    linarith only [z,t,F,dist_triangle_left v₀ x (critical j c/critical (κ₀ i) c)])))

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
