module

public import MandelbrotArea.RimReturnPlanePivotClose
public import MandelbrotArea.RimReturnPlaneSeparatorQuietShrink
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
# Keeping the full mass and shortening the period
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

/-- The horizon of the center can be shortened to the tested
index. The weight in the conclusion can still be the full mass. -/
public theorem prefix_center (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) :
    ∃ K d : ℝ, 1 ≤ K ∧ 0 < d ∧ ∀ {k i : ℕ}, Shielded c k B → ‖critical k c‖ < d →
      i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
      ε*weights c k ≤ ‖dyn c (i+1)‖*‖partialSum c (i+1)‖ →
        weights c k*proximity c i ≤ K*‖critical k c‖^2 := by
  have h := one_pos.trans_le t
  obtain ⟨K,d,u,p,F⟩ := close s f
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b) (T:=1) le_rfl e
  refine ⟨K*T^2,_,one_le_mul_of_one_le_of_one_le u (one_le_pow₀ t),div_pos p h,?_⟩
  intro k i U Y I X Z
  rw [lt_div_iff₀ h,mul_comm] at Y
  have D := F (transfer_shield U I X) (X.trans_lt Y) le_rfl (by rw [one_mul])
    (fun _ l ↦ partialSum_le (Nat.succ_le_succ (l.le.trans I))) Z
  rw [mul_assoc,← mul_pow]
  exact D.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) X 2)
    (zero_le_one.trans u))

/-- A strong visit and a large signed sum at the same
index force a center through that index. -/
public theorem strong_center (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε) :
    ∃ K d : ℝ, 1 ≤ K ∧ 0 < d ∧ ∀ {k i : ℕ}, Shielded c k B → ‖critical k c‖ < d →
      i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ → η ≤ ‖dyn c (i+1)‖ →
      ε*weights c k ≤ ‖partialSum c (i+1)‖ →
        weights c k*proximity c i ≤ K*‖critical k c‖^2 := by
  obtain ⟨K,d,u,q,F⟩ := prefix_center s f b t (mul_pos p e)
  refine ⟨K,d,u,q,?_⟩
  intro k i U Y I X V Z
  exact F U Y I X (by
    rw [mul_assoc]
    exact mul_le_mul V Z (mul_pos e (weights_pos c k)).le (norm_nonneg _))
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
