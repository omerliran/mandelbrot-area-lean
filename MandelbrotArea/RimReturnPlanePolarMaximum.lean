module

public import MandelbrotArea.RimReturnPlanePolarFields
public import MandelbrotArea.RimReturnPlanePolarGrowth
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
# A uniform maximum estimate away from the moving poles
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- A bound on a single circle gives bounds throughout the disk on each
fixed window. The constant is independent of the pole separations. -/
public theorem maximum (p : 0 < r) (v : 0 < M) (t : 0 < T)
    (h : Controlled c k H) (n : (visits c k k x r).card ≤ N)
    (j : sphere x r ⊆ patch c k T) (u : ∀ z ∈ sphere x r, ‖H z‖ ≤ 1)
    (m : z ∈ ball x r) (e : z ∈ patch c k M) :
    ‖H z‖ ≤ ((1+2*r*M)^2)^(N+1) := by
  let P := localPoles c k x r
  obtain ⟨G,a,A⟩ := h x r
  have zm := ball_subset_closedBall m
  have f : z ∉ P := avoids v e x r
  apply le_of_mul_le_mul_right _ (positive f)
  rw [mul_comm ‖H z‖,← norm_mul,← A z zm f]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (a.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl ?_ (subset_closure m)
  rw [frontier_ball _ p.ne']
  intro w b
  rw [A w (sphere_subset_closedBall b) (avoids t (j b) x r),norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (u w b)).trans
    (compare (local_count.trans (Nat.succ_le_succ n)) zm (sphere_subset_closedBall b) v
      (fun _ i ↦ far v e i))

/-- A witness which agrees with a rational field on expanding windows.
Any cutoff or other change off the windows is immaterial. -/
@[expose] public def Trace (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (Y : ι → ℂ → ℂ) :=
  ∀ M : ℝ, 1 ≤ M → ∀ᶠ i in l, ∃ H, Controlled c (κ₀ i) H ∧
    EqOn (Y i) H (patch c (κ₀ i) M)

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
