module

public import MandelbrotArea.RimReturnPlaneSeparatorNormalize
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
# One clearance constant for all shorter inverse images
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

/-- Uniform input constants for the path theorem. Both visits
are separated in scale from every preimage through the lag. -/
public theorem Portion.margins (t : 1 ≤ T) (e : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {k i m : ℕ}, Portion c k i m B T η →
      (∀ n ≤ k, ∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ T^2*B*dist y c) ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧
      ∀ j ≤ m+1, ∀ z, (quad c)^[j] z = 0 →
        ‖critical i c‖ ≤ A*dist (critical i c) z ∧
        ‖critical k c‖ ≤ A*dist z (critical i c) := by
  let A := max 1 (T/η)
  refine ⟨A,le_max_left ..,?_⟩
  intro k i m w
  refine ⟨?_,w.size,?_⟩
  · rintro n l y ⟨j,r,E⟩
    apply (pow_le_pow_left₀ (norm_nonneg _) w.size 2).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.shield j (r.trans l) y E) (sq_nonneg _)
  intro j l z o
  have W : T*‖critical k c‖ ≤ A*dist z (critical i c) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show T/η ≤ A from le_max_right ..) dist_nonneg)
    rw [div_mul_eq_mul_div,le_div_iff₀ e]
    linarith only [mul_le_mul_of_nonneg_left (w.avoid j l z o) (zero_le_one.trans t)]
  exact ⟨by rw [dist_comm]; exact w.size.trans W,
    (le_mul_of_one_le_left (norm_nonneg _) t).trans W⟩

public theorem margins (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {k i m : ℕ}, Ends c k i m B T η →
      (∀ n ≤ k, ∀ y ∈ zeros c n, ‖critical i c‖^2 ≤ T^2*B*dist y c) ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧
      ∀ j ≤ m+1, ∀ z, (quad c)^[j] z = 0 →
        ‖critical i c‖ ≤ A*dist (critical i c) z ∧
        ‖critical k c‖ ≤ A*dist z (critical i c) := by
  obtain ⟨d,p,H⟩ := portions s b t e
  obtain ⟨A,r,J⟩ := Portion.margins (c:=c) (B:=B) t p
  exact ⟨A,r,fun w ↦ J (H w)⟩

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
