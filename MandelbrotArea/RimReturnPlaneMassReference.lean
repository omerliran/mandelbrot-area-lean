module

public import MandelbrotArea.RimReturnPlaneMassMarker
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

/-!
# One earlier complex reciprocal sum controls the common velocity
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

/-- Only one complex reciprocal sum is needed to control the absolute
velocity. No inequality on the sum of the absolute values is assumed. -/
public theorem reference (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (e : 0 < ε) (K : ℝ) :
    ∃ A d δ : ℝ, 1 ≤ A ∧ 0 < d ∧ 0 < δ ∧ ∀ {k : ℕ}, Shielded c k B →
      ‖critical k c‖ < d → Small c k δ →
      ∃ h < k, (∀ i ≤ h, ‖critical h c‖ ≤ ‖critical i c‖) ∧
        K*‖critical k c‖ < ‖critical h c‖ ∧ ‖critical h c‖ ≤ A*‖critical k c‖ ∧
        ‖critical k c‖^2*‖velocity c k‖ ≤
          ε*(‖partialSum c (h+1)‖ + ‖critical k c‖^2/proximity c k) := by
  let T := max 1 (256/ε)
  have a : 1 ≤ T := le_max_left ..
  have z : 256 ≤ T*ε := (div_le_iff₀ e).mp (le_max_right ..)
  obtain ⟨A,d,u,p,G⟩ := marker s f b a K
  have L := Real.log_nonneg u
  have x : 0 < 1 + Real.log A := by positivity
  refine ⟨A,d,ε/(1+Real.log A),u,p,div_pos e x,?_⟩
  intro k H U Q
  obtain ⟨h,l,m,v,w,j⟩ := G H U
  have r := norm_pos_iff.mpr (s.no_center k)
  have W : ‖Moment.point c k h‖ ≤ A := by rwa [Moment.point,norm_div,div_le_iff₀ r]
  have J := Q.velocity_bound s l.le u W
  rw [div_mul_cancel₀ _ x.ne'] at J
  have t := proximity_pos s.exceptional_mem.2 k
  have V : ‖critical k c‖^2*‖velocity c h‖ ≤ ε*‖partialSum c (h+1)‖ := by
    apply le_of_mul_le_mul_left _ (one_pos.trans_le a)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (s.no_center h))
    linarith only [mul_le_mul_of_nonneg_right (j.trans (mul_le_mul_of_nonneg_right z
      (norm_nonneg (critical h c)))) (norm_nonneg (partialSum c (h+1))),
      congrArg (T*‖critical k c‖^2 * ·) (reaction_product s h)]
  have X := norm_sub_le_norm_sub_add_norm_sub (velocity c k) (velocity c h) 0
  rw [sub_zero,sub_zero,norm_sub_rev (velocity c k)] at X
  refine ⟨h,l,m,v,w,?_⟩
  have D : ‖critical k c‖^2*‖velocity c h-velocity c k‖ ≤ ε*(‖critical k c‖^2/proximity c k) := by
    rw [← mul_div_assoc,le_div_iff₀ t]
    linarith only [mul_le_mul_of_nonneg_left J (sq_nonneg ‖critical k c‖)]
  linarith only [V,D,mul_le_mul_of_nonneg_left X (sq_nonneg ‖critical k c‖)]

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
