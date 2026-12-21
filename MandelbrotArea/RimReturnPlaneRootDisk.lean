module

public import MandelbrotArea.RimReturnPlaneRootReturn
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
# Inverse disks for every precritical test point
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- Unrestricted duration and arbitrary starting point. The inverse
near each nonzero test root costs two powers of its landing slope.
There is no assumption of a collision among the critical values. -/
public theorem disk (b : 1 ≤ B) (t : 1 ≤ T) (a : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x z : ℂ} {k j n : ℕ} {L r : ℝ},
      InfiniteReturns c → Shielded c k B → 0 < j → j ≤ k+1 → ‖x‖ ≤ T →
      (quad c)^[j] (critical k c*x) = 0 → 1 ≤ L →
      ‖mulAt c (critical k c*x) j‖ ≤ L → 0 < r → L^2*r ≤ δ →
      0 < n → Continuation.Avoid c (critical k c) z n α →
      (quad c)^[n] z ∈ closedBall (critical k c*x) (‖critical k c‖*r) →
      ∃ G, Lift c G ((quad c)^[n] z) n (250*(‖critical k c‖*r)) ∧
        G ((quad c)^[n] z) = z := by
  obtain ⟨A,_,F⟩ := forward_mark b a 0
  obtain ⟨D,p,H⟩ := late b t A
  obtain ⟨d,q,J⟩ := before b
  refine ⟨min (D/1026) (d/1025),lt_min (by positivity) (by positivity),?_⟩
  intro c x z k j n L r s h j₀ j₁ e y l g r₀ V n₀ U m
  have v := norm_pos_iff.mpr (s.no_center k)
  have P := one_pos.trans_le l
  have X := le_min_iff.mp V
  have W : 1025*(L*r) ≤ d := by
    linarith only [X.2,mul_le_mul_of_nonneg_right (le_self_pow₀ l (by decide : 2 ≠ 0)) r₀.le]
  have Y (i : ℕ) (i₀ : 0 < i) (i₁ : i ≤ j) :
      1025*(‖critical k c‖*r) ≤ dist ((quad c)^[i] (critical k c*x)) (critical k c*x) := by
    apply le_of_mul_le_mul_left _ P
    linarith only [J s h j₁ y g i₀ i₁,mul_le_mul_of_nonneg_right W v.le]
  have O := Y j j₀ le_rfl
  rw [y,dist_zero_left,norm_mul] at O
  have Q : 1025*r ≤ ‖x‖ := by
    apply le_of_mul_le_mul_left _ v
    linarith only [O]
  have S (i : ℕ) (E : dist (Moment.point c k i) x ≤ 1025*r) : After c k A i := by
    apply H s h j₁ e y l g
    linarith only [mul_le_mul_of_nonneg_left E (sq_nonneg L),X.1,p]
  exact F s h r₀ Q n₀ S m U (mem_closedBall_self (mul_pos v r₀).le) (no_look y Y m n)
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
