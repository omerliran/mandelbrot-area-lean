module

public import MandelbrotArea.RimReturnPlaneSurvivorSparse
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
# Arbitrarily close returns with a forbidden central disk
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
namespace Survivor
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

open Duo Delivery
variable {σ₀ : ι → ℕ}

/-- Every compact subset of the regular set may be forbidden along
the return, in addition to the whole tube and a fixed central disk. -/
@[expose] public def returning (c : ℂ) (k j : ℕ) (α : ℝ) (o : ℂ) (r : ℝ)
    (S : Set ℂ) (z : ℂ) (n : ℕ) :=
  let u := critical k c
  let y := (quad c)^[n] z
  z ∈ closedBall (u*o) (‖u‖*r) ∧ 0 < n ∧ y ∈ closedBall (u*o) (‖u‖*r) ∧
    (∀ i < n, (quad c)^[i] z ∉ physical u S) ∧
    (∀ i ≤ n, (quad c)^[i] z/u ∉ tube c k j α) ∧
    ∀ i < n, Real.sqrt α * ‖u‖ ≤ ‖(quad c)^[i] z‖

public theorem PathBarrier.backtrack {K₁ : Set ℂ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (f : PathBarrier (L:Filter ι) c κ₀ σ₀ α S W) (a : 0 < α)
    (g : o ∈ Reach.clear (L:Filter ι) c κ₀) (j : o ∈ frontier W)
    (m : K₁ ⊆ W) (k : IsCompact K₁) (p : 0 < r) (t : 0 < d) :
    ∀ᶠ i in (L:Filter ι), ∃ z : ℂ, ∃ n : ℕ,
      returning c (κ₀ i) (σ₀ i) α o r K₁ z n ∧
      ¬(10^20 ≤ ‖deriv ((quad c)^[n]) z‖ ∧ ∃ G, Lift c G ((quad c)^[n] z) n
        (‖critical (κ₀ i) c‖*d) ∧ G ((quad c)^[n] z) = z) := by
  obtain ⟨J,b,l,H⟩ := f.target
  have O : o ∉ limitTube (L:Filter ι) c κ₀ σ₀ α := by
    rw [f.opened.frontier_eq] at j
    exact fun u ↦ j.2 (f.regular ⟨u,g⟩)
  obtain ⟨R,q,A⟩ := outside L s O
  have V := f.blocked_returns o g j _ (union_subset b m) (l.union k) _ d (lt_min p q) t
  filter_upwards [V,A,H] with i v e h
  unfold Fast at v
  push Not at v
  obtain ⟨z,Z,n,n₀,y,D,B⟩ := v
  have P := (norm_nonneg (critical (κ₀ i) c))
  have I := closedBall_subset_closedBall (x:=critical (κ₀ i) c*o)
    (mul_le_mul_of_nonneg_left (min_le_left r R) P)
  have Y := e _ (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left (min_le_right _ _) P) y)
  have U : ∀ j < n, (quad c)^[j] z ∉ physical (critical (κ₀ i) c) J :=
    fun j l u ↦ D j l (image_mono subset_union_left u)
  refine ⟨z,n,⟨I Z,n₀,I y,fun j l u ↦ D j l (image_mono subset_union_right u),
    fun _ t ↦ h.missed U Y t,fun _ t ↦ h.lower a U Y t⟩,?_⟩
  intro E
  obtain ⟨t,G,w,F⟩ := E
  exact B t G w F

end Survivor

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
