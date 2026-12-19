module

public import MandelbrotArea.RimReturnPlaneFlightRemovable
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
# Finite approximations of a closed postcritical limit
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
variable {Z : Set ℂ}

/-- At finite resolution, all the bounded posts lie near the closed set.
No bound on the time of the post is imposed. -/
@[expose] public def Near (c : ℂ) (Z : Set ℂ) (ε : ℝ) (k : ℕ) :=
  ∀ r : ℝ, ε ≤ r → 0 < r → ∀ j : ℕ, ‖critical j c/critical k c‖ ≤ 1/r →
    ∃ z ∈ Z, dist (critical j c/critical k c) z ≤ r

public lemma Near.relax (h : Near c Z ε k) (v : ε ≤ δ) : Near c Z δ k :=
  fun r m ↦ h r (v.trans m)

/-- Compactness controls every time even when the orbit at each scale has
infinitely many separate visits in a bounded region. -/
public theorem near_eventually (L : Ultrafilter ι) (c : ℂ) (κ₀ : ι → ℕ) (p : 0 < ε) :
    ∀ᶠ i in (L:Filter ι), Near c (postLimit (L:Filter ι) c κ₀) ε (κ₀ i) := by
  let Z := postLimit (L:Filter ι) c κ₀
  let C := closedBall (0:ℂ) (1/ε) ∩ ⋂ z ∈ Z, {x : ℂ | ε ≤ dist x z}
  have k : IsCompact C := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun _ _ ↦ isClosed_le continuous_const
      (continuous_id.dist continuous_const))
  have i : C ⊆ Zᶜ := by
    intro x v j
    have d : ε ≤ dist x x := mem_iInter₂.mp v.2 x j
    exact p.not_ge (by simpa using d)
  obtain ⟨δ,a,G⟩ := clear_compact L k i
  filter_upwards [G] with i h r m _ j u
  by_contra! H
  have v : critical j c/critical (κ₀ i) c ∈ C :=
    ⟨mem_closedBall_zero_iff.mpr (u.trans (one_div_le_one_div_of_le p m)),
      mem_iInter₂.mpr (fun z w ↦ m.trans (H z w).le)⟩
  have d := h _ v j
  rw [dist_self] at d
  exact a.not_ge d

public theorem near_subset [l.NeBot] (h : IsClosed Z)
    (e : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, Near c Z r (κ₀ i)) : postLimit l c κ₀ ⊆ Z := by
  intro x m
  apply h.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε p
  obtain ⟨r,a,b⟩ := exists_between (lt_min (half_pos p)
    (one_div_pos.mpr (show 0 < ‖x‖+1 by positivity)))
  obtain ⟨i,⟨j,w⟩,H⟩ := ((m r a).and (e _ a)).exists
  have q := b.trans_le (min_le_right _ _)
  have z : ‖x‖+1 ≤ 1/r := (le_one_div (by positivity) a).mpr q.le
  have v : r ≤ 1 := q.le.trans ((one_div_le_one_div_of_le one_pos
    (by linarith only [norm_nonneg x] : 1 ≤ ‖x‖+1)).trans (by norm_num))
  have A := dist_triangle (critical j c/critical (κ₀ i) c) x 0
  rw [dist_zero_right,dist_zero_right] at A
  obtain ⟨y,u,d⟩ := H r le_rfl a j (by linarith only [A,w,v,z])
  refine ⟨y,u,?_⟩
  linarith only [d,w,b.trans_le (min_le_left _ _),
    dist_triangle_left x y (critical j c/critical (κ₀ i) c)]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
