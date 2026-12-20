module

public import MandelbrotArea.RimReturnPlaneMotionRateGap
public import MandelbrotArea.RimReturnPlanePunctureBoundary
public import MandelbrotArea.RimReturnPlanePostRank
public import MandelbrotArea.RimReturnGapHullTrap
public import MandelbrotArea.RescaleContactPath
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
# Inverse continuation for arbitrary depths at a shielded scale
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

/-- Away from a closed countable set of targets, a whole target
neighborhood admits uniformly controlled inverse continuation to zero.
The depth need not be a first entrance or a multiple of a shorter time. -/
public theorem target_near (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B) :
    ∃ E : Set ℂ, E.Countable ∧ IsClosed E ∧
      ∀ y ∉ E, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ᶠ i in (L:Filter ι),
        (∀ j ≤ κ₀ i, ε ≤ dist (critical j c/critical (κ₀ i) c) y) ∧
        ∀ w ∈ ball y ε, ∀ n : ℕ, 0 < n → n ≤ κ₀ i →
          Landing c (critical (κ₀ i) c) n w K := by
  let D := openTargets (L:Filter ι) c κ₀ (fun _ ↦ 0)
  have C : Dᶜ.Countable := by
    apply (initial_countable L s b h).mono
    apply compl_subset_compl.mpr
    rintro z ⟨d,p,q⟩
    refine ⟨d,p,fun m ↦ ?_⟩
    filter_upwards [q] with i u j r
    simp only [mul_zero,add_zero] at r
    exact u.2 j (Nat.lt_succ_of_le r)
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  have P := one_pos.trans_le a
  have Z : 0 ∈ D := by
    refine ⟨1/A,one_div_pos.mpr P,fun m ↦ ?_⟩
    filter_upwards [h] with v u i z
    simp only [mul_zero,add_zero] at z
    have W := F s u (norm_nonneg _)
    rw [dist_zero_right,norm_div,div_le_div_iff₀ P W.pos,one_mul,mul_comm]
    exact W.earlier i z
  obtain ⟨o,_,g⟩ := target_plane s C Z
  refine ⟨Dᶜ,C,o.isClosed_compl,?_⟩
  intro y m
  have v : y ∈ D := not_not.mp m
  obtain ⟨r,p,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds v)
  obtain ⟨K,k,G⟩ := compact_landing s (isCompact_closedBall _ _) q (fun w j ↦ g _ (q j))
  obtain ⟨d,t,X⟩ := v
  refine ⟨min d r,K,lt_min t p,k,?_⟩
  filter_upwards [X 0,G 0] with i x₀ y₀
  simp only [zero_mul,add_zero] at x₀ y₀
  exact ⟨fun j l ↦ (min_le_left ..).trans (x₀ j l),
    fun w u ↦ y₀ _ (mem_closedBall.mpr ((mem_ball.mp u).le.trans (min_le_right ..)))⟩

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
