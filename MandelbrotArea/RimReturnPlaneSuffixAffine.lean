module

public import MandelbrotArea.RimReturnPlaneSuffixInput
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
# Uniform two-variable approximation on arbitrary subintervals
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

public theorem affine_wide (s : InfiniteReturns c) (p : 0 < R) (e : 0 < ε) (u : ε ≤ 1)
    (W : Wide c k j (4096*R/ε)) (l : j ≤ i) (m : i ≤ n) (b : n ≤ k)
    (g : expense c a v i n ≤ R) :
    ‖track c a v i n-critical n c-dyn c n*linear c a v i n‖ ≤
      ε*expense c a v i n*‖dyn c n‖ := by
  have P : Wide c k i (4096*R/ε) := fun i n x ↦ W i n (l.trans x)
  have H := project s p e u P (trajectory s u g) m le_rfl le_rfl b
  rw [forecast,Nat.sub_self,iterate_zero_apply,
      show ∀ x y : ℂ, x/dyn c n-y=(x-dyn c n*y)/dyn c n by
        intros; rw [sub_div,mul_div_cancel_left₀ _ (s.nonzero n)],
      norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero n))] at H
  exact H

/-- Uniform joint approximation on every subinterval. The endpoint
does not have to be the final visit. Only the reciprocal derivative
mass strictly after the chosen starting time enters the expense. -/
public theorem affine (b : 1 ≤ B) (t : 0 < L) (p : 0 < β) (e : 0 < ε) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {c : ℂ} {k j : ℕ},
      InfiniteReturns c → Shielded c k B → β ≤ ‖dyn c (k+1)‖ →
      Quiet c k j A η → ∀ {i n : ℕ}, j ≤ i → i ≤ n → n ≤ k → ∀ a v : ℂ,
      expense c a v i n ≤ L*‖critical k c‖^2 →
      ‖track c a v i n-critical n c-dyn c n*linear c a v i n‖ ≤
        ε*expense c a v i n*‖dyn c n‖ := by
  have o := lt_min e one_pos
  obtain ⟨A,η,a,d,H⟩ := wide b (show 0 < 4096*L/min ε 1 by positivity) p
  refine ⟨A,η,a,d,?_⟩
  intro c k j s U Y Q i n l m u a v W
  have P := H s U Y Q
  rw [show 4096*L/min ε 1*‖critical k c‖^2=4096*(L*‖critical k c‖^2)/min ε 1 by ring] at P
  have r := mul_pos t (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k)))
  refine (affine_wide s r o (min_le_right ..) P l m u W).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..)
    ((norm_nonneg _).trans (expense_bound c a v m))) (norm_nonneg _)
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
