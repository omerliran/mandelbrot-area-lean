module

public import MandelbrotArea.RimReturnPlaneFlightDepth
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
# All but countably many limiting positions require arbitrary preimage depth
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
open Sweep.LimitPosts
variable {S₀ : ℝ → ℕ → Prop} {Q : ℕ → Prop}

@[expose] public def postLimit (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) : Set ℂ :=
  {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    ∃ j : ℕ, dist (critical j c/critical (κ₀ i) c) x ≤ ε}

/-- Every neighborhood is hit. For every depth, some smaller neighborhood
is eventually hit only by posts beyond that depth. -/
@[expose] public def deepLimit (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) : Set ℂ :=
  {x ∈ postLimit l c κ₀ | x ≠ 0 ∧ ∀ A : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in l,
    ∀ j : ℕ, dist (critical j c/critical (κ₀ i) c) x ≤ ε → After c (κ₀ i) A j}

public theorem shallow_countable (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ i, Shielded c (κ₀ i) B) :
    (postLimit (L:Filter ι) c κ₀ \ deepLimit (L:Filter ι) c κ₀).Countable := by
  have H (n : ℕ) : (boundedDepth (L:Filter ι) c κ₀ (max B n)).Countable :=
    depth_countable L s (b.trans (le_max_left _ _)) (fun i j t w e ↦
      (h i j t w e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  apply ((Set.countable_iUnion H).insert 0).mono
  rintro x ⟨X,Y⟩
  by_contra u
  refine Y ⟨X,fun v ↦ u (Or.inl v),?_⟩
  intro A
  obtain ⟨n,p⟩ := exists_nat_gt A
  have V : x ∉ boundedDepth (L:Filter ι) c κ₀ (max B n) :=
    fun e ↦ u (Or.inr (mem_iUnion.mpr ⟨n,e⟩))
  obtain ⟨ε,e,w⟩ := not_forall.mp V |>.imp fun _ g ↦ not_imp.mp g
  refine ⟨ε,e,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr w] with i z
  intro j q
  rcases split_time (h i) (le_max_left B (n:ℝ)) j with r|⟨a,d,y,v,g,m⟩
  · exact (z ⟨j,r,q⟩).elim
  exact ⟨a,d,y,v,g,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (p.le.trans (le_max_right _ _)) dist_nonneg) m⟩

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
