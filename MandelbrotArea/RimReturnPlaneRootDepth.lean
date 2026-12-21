module

public import MandelbrotArea.RimReturnPlaneRootSeparation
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
# A depth test for arbitrarily late visits to finite precritical points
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

/-- Depth before a visit to any marked preimage.  The visit may
occur arbitrarily far along the critical orbit. -/
public theorem late (b : 1 ≤ B) (t : 1 ≤ T) (A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x : ℂ} {k i j : ℕ} {L : ℝ},
      InfiniteReturns c → Shielded c k B → j ≤ k+1 → ‖x‖ ≤ T →
      (quad c)^[j] (critical k c*x) = 0 → 1 ≤ L →
      ‖mulAt c (critical k c*x) j‖ ≤ L →
      L^2*dist (Moment.point c k i) x < δ → After c k A i := by
  obtain ⟨δ,d,H⟩ := separation (b.trans (le_max_left B A))
    (show 1 ≤ T+1 by linarith)
  refine ⟨_,lt_min d one_pos,?_⟩
  intro c x k i j L s h n e g y w v
  rcases split_time h (le_max_left B A) i with U|U
  · have Q : WideFlat.Shield c (max k i) ‖critical k c‖ (max B A) := by
      rcases le_total k i with a|a
      · rwa [max_eq_right a]
      rw [max_eq_left a]
      exact protects h (le_max_left ..)
    have F : dist (Moment.point c k i) x < 1 :=
      lt_of_le_of_lt (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ y))
        (v.trans_le (min_le_right ..))
    have Z : ‖Moment.point c k i‖ ≤ T+1 := by
      rw [dist_eq_norm] at F
      linarith only [F,e,norm_sub_norm_le (Moment.point c k i) x]
    have P := norm_pos_iff.mpr (s.no_center k)
    rw [Moment.point,norm_div,div_le_iff₀ P] at Z
    have C := H s Q (le_max_right k i) (n.trans (Nat.succ_le_succ (le_max_left ..))) Z g y w
    have X := mul_lt_mul_of_pos_right (v.trans_le (min_le_left ..)) P
    have Y : dist (critical i c) (critical k c*x) =
        ‖critical k c‖*dist (Moment.point c k i) x := by
      rw [← Continuation.dilate,Moment.point,mul_div_cancel₀ _ (s.no_center _)]
    rw [Y] at C
    linarith only [X,C]
  obtain ⟨l,p,u,z,a,Y⟩ := U
  exact ⟨l,p,u,z,a,(mul_le_mul_of_nonneg_right (le_max_right B A) dist_nonneg).trans_lt Y⟩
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
