module

public import MandelbrotArea.RimReturnPlanePivotSigned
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
# A large response forces a close center at the same horizon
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
namespace Pivot
open Revisit

/-- A large absolute response forces a center on the mass scale.
The same conclusion holds with any upper bound W for the earlier
signed sums in place of the full mass. -/
public theorem close (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) :
    ∃ K d : ℝ, 1 ≤ K ∧ 0 < d ∧ ∀ {k i : ℕ} {W : ℝ}, Shielded c k B →
      ‖critical k c‖ < d → i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
      (∀ m < k, ‖partialSum c (m+1)‖ ≤ W) →
      ε*W ≤ ‖dyn c (i+1)‖*‖partialSum c (i+1)‖ →
        W*proximity c k ≤ K*‖critical k c‖^2 := by
  have h := one_pos.trans_le t
  let α := ε/(2*T^2)
  have q : 0 < α := by unfold α;positivity
  obtain ⟨A,C,d,_,_,p,F⟩ := signed s f b t q 1
  refine ⟨_,d,le_max_left 1 (16*T^2*Real.log (C*T)/ε),p,?_⟩
  intro k i W U Y I X V Z
  obtain ⟨m,_,l,_,_,_,G⟩ := F U Y
  have D := G i I T t X
  have R : T^2*α = ε/2 := by unfold α;field_simp
  have J := mul_le_mul_of_nonneg_left (V m l) (show 0 ≤ T^2*α by positivity)
  rw [R] at J
  have H : ε*W ≤ 16*T^2*Real.log (C*T)*(‖critical k c‖^2/proximity c k) := by
    linarith only [J,D,Z,congrArg (fun z ↦ z*‖partialSum c (m+1)‖) R]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ e]
  rw [← mul_div_assoc,le_div_iff₀ (proximity_pos s.exceptional_mem.2 k)] at H
  linarith only [H]

/-- Test a large product at its own cutoff. -/
public theorem local_center (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (e : 0 < ε) :
    ∃ K d : ℝ, 1 ≤ K ∧ 0 < d ∧ ∀ {k : ℕ}, Shielded c k B → ‖critical k c‖ < d →
      ε*weights c k ≤ ‖dyn c (k+1)‖*‖partialSum c (k+1)‖ →
        weights c k*proximity c k ≤ K*‖critical k c‖^2 := by
  obtain ⟨K,d,u,p,F⟩ := close s f b (T:=1) le_rfl e
  refine ⟨K,d,u,p,?_⟩
  intro k U Y H
  exact F U Y le_rfl (by rw [one_mul]) (fun _ l ↦ partialSum_le (Nat.succ_le_succ l.le)) H
end Pivot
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
