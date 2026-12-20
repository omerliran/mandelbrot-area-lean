module

public import MandelbrotArea.RimReturnPlaneSeparatorRoad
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
# Changing the phase path to normalized coordinates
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

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span

/-- Change from physical phase coordinates to coordinates in which
the first visit is zero. Both the width and the step size are
measured relative to the terminal orbit value. -/
public theorem normalized_path (s : InfiniteReturns c) (κ ν : ι → ℕ)
    (Z : ι → ℂ) (v : ι) (x y : ℂ)
    (Y : Z v = x/critical (κ v) c)
    (p : 0 < K) (q : 0 < ρ) (n : y ≠ x)
    (b : dist y x ≤ M*‖critical (κ v) c‖)
    (a : 4*ρ*‖critical (κ v) c‖ ≤ d*dist y x)
    (g : ∀ ε : ℝ, 0 < ε → Rescaling.Growth.Crossing
      (Rescaling.Growth.Tube x (poles c (ν v) C) K d (dist y x))
      (ε*dist y x) x y) :
    let F := segment c κ ν Z v
    let z := y/critical (κ v) c - Z v
    z ≠ 0 ∧ Rescaling.Growth.Crossing (corridor F (K*M) C ρ) ρ 0 z := by
  intro F z
  let u := critical (κ v) c
  let φ : ℂ → ℂ := fun w ↦ w/u-Z v
  let ψ : ℂ → ℂ := fun w ↦ u*(Z v+w)
  have t : u ≠ 0 := s.no_center _
  have r := norm_pos_iff.mpr t
  have B : φ x = 0 := by unfold φ u; rw [Y,sub_self]
  have D (z w) : dist (φ z) (φ w) = dist z w / ‖u‖ := by
    unfold φ
    rw [dist_sub_right,Plane.scale_dist]
  have N (w) : φ (ψ w) = w := by
    unfold φ ψ
    rw [mul_div_cancel_left₀ _ t,add_sub_cancel_left]
  have P (w) (h : F w = 0) (j : ‖deriv F w‖ ≤ C) : ψ w ∈ poles c (ν v) C := by
    constructor
    · have H := (div_eq_zero_iff.mp h).resolve_right t
      exact H
    change ‖deriv (segment c κ ν Z v) w‖ ≤ C at j
    rw [slope,returns_deriv s] at j
    exact j
  have X (w) (h : w ∈ Rescaling.Growth.Tube x (poles c (ν v) C) K d (dist y x)) :
      φ w ∈ corridor F (K*M) C ρ := by
    constructor
    · rw [← dist_zero_right,← B,D,div_le_iff₀ r,mul_assoc]
      exact h.1.trans (mul_le_mul_of_nonneg_left b p.le)
    intro j e H
    rw [← N j,D,le_div_iff₀ r]
    exact a.trans (h.2 _ (P j e H))
  have T := dist_pos.mpr n
  refine ⟨?_,?_⟩
  · have A := D y x
    rw [B] at A
    exact dist_pos.mp (A.symm ▸ div_pos T r)
  intro Q O J
  refine g (ρ*‖u‖/dist y x) (by positivity) (fun z ↦ Q (φ z)) (by rw [B]; exact O) ?_
  intro i h j e l
  apply J _ (X _ h) _ (X _ e)
  rw [D,div_le_iff₀ r]
  rwa [div_mul_cancel₀ _ T.ne'] at l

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
