module

public import MandelbrotArea.RimReturnPlaneSuffixRange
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Relative phase derivative on a moving block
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}
variable {Z₁ X₁ : ℕ → ℂ} {U₀ : ℕ → ℝ}
open Intervals Intervals.Allowance Intervals.Allowance.Tangent
open Intervals.Allowance.Tangent.Signed
variable {D₅ E₅ F₅ R₅ : ℝ}

/-- The phase derivative for a perturbed orbit over one block. -/
public theorem derivative (s : InfiniteReturns c) (p : 0 < R) (e : 0 < ε) (u : ε ≤ 1)
    (W : Wide c n j (4096*(2*R)/ε)) (m : j ≤ n)
    (g : expense c a v j n ≤ R) :
    ‖deriv ((quad a)^[n-j]) (critical j c+dyn c j*v)*dyn c j-dyn c n‖ ≤
      8*ε*‖dyn c n‖ := by
  let Y := fun z ↦ critical j c+dyn c j*z
  let F := fun z ↦ track c a z j n-critical n c-dyn c n*linear c a z j n
  have D (z : ℂ) : HasDerivAt Y (dyn c j) z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (dyn c j)).const_add (critical j c))
  have A : AnalyticOnNhd ℂ F (ball v R) := by
    intro z _
    have YZ : AnalyticAt ℂ Y z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (((iterate_entire a (n-j) (Y z) (mem_univ _)).comp YZ).sub analyticAt_const).sub
      (analyticAt_const.mul (analyticAt_id.add analyticAt_const))
  have Q : HasDerivAt F (deriv ((quad a)^[n-j]) (Y v)*dyn c j-dyn c n) v := by
    have H := ((iterate_entire a (n-j) (Y v) (mem_univ _)).differentiableAt.hasDerivAt.comp
      v (D v)).sub_const (critical n c)
    simpa only [mul_one] using! H.fun_sub
      (((hasDerivAt_id' v).add_const ((partialSum c (n+1)-partialSum c (j+1))*(a-c))).const_mul
        (dyn c n))
  have H (z) (h : z ∈ ball v R) : ‖F z‖ ≤ ε*(2*R)*‖dyn c n‖ := by
    have r := mem_ball.mp h
    rw [dist_eq_norm] at r
    have V : expense c a z j n ≤ 2*R := by
      unfold expense at g ⊢
      linarith only [g,r,norm_sub_norm_le z v]
    exact (affine_wide s (by positivity : 0 < 2*R) e u W le_rfl m le_rfl V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left V e.le) (norm_nonneg _))
  have G := Revisit.half_derivative p A H (mem_closedBall_self (half_pos p).le)
  rw [Q.deriv,le_div_iff₀ p] at G
  apply le_of_mul_le_mul_right _ p
  linarith only [G]
end Suffix
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
