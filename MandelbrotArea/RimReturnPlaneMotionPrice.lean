module

public import MandelbrotArea.RimReturnPlaneMotionPrefix
public import MandelbrotArea.RimReturnPlaneMotionMeeting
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
# Uniform bound for a center obtained at a meeting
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

/-- The uniform price of an intersection realized in a fixed
number of passes through the expanding disk. -/
@[expose] public def price (G K C M r : ℝ) (n : ℕ) :=
  G*K^n * C^2 * (8*M/(r/(2*M))^n)

public theorem priced_meeting
    (e : critical i a ≠ 0) (e₀ : dyn a i ≠ 0)
    (p : 0 < r) (m₀ : 0 < K) (h : Stretch (relativeMap a i j) 1 (2*r) L K)
    (g : ∀ t ≤ n, dist (sample i j t a) 1 ≤ r)
    (v : a ∈ ball c D) (y : Pull c D m Y)
    (w : sample i j n a = Y a / critical i a)
    (u : ‖dyn a (i+1)‖ ≤ B) (l : ‖mulAt a (Y a) m‖ ≤ C)
    (z : dist a c * ‖deriv (fun b ↦ sample i j n b - Y b / critical i b) a‖ ≤
      8*M/(r/(2*M))^n) :
    FirstHit a (i+n*(j-i)+m) ∧
      dist a c * ‖centerDerivative a (i+n*(j-i)+m)‖ ≤ price B K C M r n := by
  have U : critical (i+n*(j-i)) a = Y a := by
    unfold sample at w
    exact mul_right_cancel₀ e ((div_eq_div_iff e e).mp w)
  obtain ⟨G,H⟩ := sample_price e e₀ p m₀ h g
  refine ⟨first_at_meeting v y G U,?_⟩
  have A := H.trans (mul_le_mul_of_nonneg_right u (pow_nonneg m₀.le n))
  have F := mul_le_mul A (pow_le_pow_left₀ (norm_nonneg _) l 2) (sq_nonneg _)
    (le_trans (by positivity) A)
  have Q := mul_le_mul F z (by positivity) (le_trans (by positivity) F)
  rw [meeting_score e G v y U]
  apply le_trans _ Q
  unfold sample
  exact le_of_eq (by ring)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
