module

public import MandelbrotArea.RimReturnPlaneMotionDense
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
# Uniform landings across compact sets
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
public lemma Landing.enlarge (h : Landing c u n x K) (l : K ≤ M) :
    Landing c u n x M := by
  intro z a
  obtain ⟨w,b,d,g⟩ := h z a
  exact ⟨w,b,d.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)),
    g.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩

/-- One landing constant for a compact family of targets, independent
of the eventual number of extra lags. -/
public theorem compact_landing (s : InfiniteReturns c) (p : IsCompact S)
    (h : S ⊆ openTargets l c κ₀ ν₀) (f : ∀ x ∈ S, landable l c κ₀ ν₀ x) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ᶠ v in l, ∀ y ∈ S,
      ∀ n : ℕ, 0 < n → n ≤ κ₀ v + m*ν₀ v → Landing c (critical (κ₀ v) c) n y K := by
  apply p.induction_on (p:=fun U ↦ ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ᶠ v in l, ∀ y ∈ U,
    ∀ n : ℕ, 0 < n → n ≤ κ₀ v + m*ν₀ v → Landing c (critical (κ₀ v) c) n y K)
  · exact ⟨1,one_pos,fun _ ↦ Eventually.of_forall fun _ _ i ↦ i.elim⟩
  · rintro U V a ⟨K,b,W⟩
    exact ⟨K,b,fun m ↦ (W m).mono fun _ z y u ↦ z y (a u)⟩
  · rintro U V ⟨K,k,H⟩ ⟨M,m,G⟩
    refine ⟨max K M,lt_max_of_lt_left k,?_⟩
    intro j
    filter_upwards [H j,G j] with v a b y q n t u
    rcases q with z|z
    · exact (a y z n t u).enlarge (le_max_left ..)
    exact (b y z n t u).enlarge (le_max_right ..)
  intro x o
  obtain ⟨d,a,H⟩ := h o
  obtain ⟨K,b,F⟩ := f x o
  refine ⟨ball x (d/64),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
    2*(K+d/2),by positivity,?_⟩
  intro m
  filter_upwards [H m,F m] with v A B y l n t e
  have Q := mem_ball.mp l
  apply (B n t e).move (half_pos a) b (s.no_center _) t
    (by rw [dist_comm]; linarith only [a,Q])
  intro i j
  linarith only [A i (j.le.trans e),dist_triangle (critical i c/critical (κ₀ v) c) y x,Q,a]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
