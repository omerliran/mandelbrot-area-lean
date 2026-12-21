module

public import MandelbrotArea.RimReturnPlaneSuffixEventual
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
# Simultaneous estimates at a weak terminal visit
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

/-- At a shielded endpoint small terminal derivative forces an
earlier label within a constant multiple of the derivative scale.
All constants are independent of the size of the derivative. -/
public theorem weak (b : 1 ≤ B) (m : 1 ≤ M) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c →
      Shielded c n B → proximity c n*weights c n ≤ M*‖critical n c‖^2 →
      45*M*‖dyn c (n+1)‖ ≤ 2 →
        ∃ i < n, dist (critical i c) (critical n c) < C*‖dyn c (n+1)‖*‖critical n c‖ ∧
          ‖dyn c i‖ < C*‖dyn c n‖ ∧ weights c n < C*weights c (n-i) ∧
          A*‖critical n c‖^2 < proximity c n*weights c (n-i) ∧
          ¬ InjOn ((quad c)^[n-i]) (ball c (4718592*proximity c n*weights c (n-i))) := by
  obtain ⟨α,p,h,F⟩ := Extension.base b
  have o := one_pos.trans_le m
  let C := 64*4718592*M/α^2
  have c₀ : 0 < C := by unfold C;positivity
  have t : C*α^2 = 64*4718592*M := div_mul_cancel₀ _ (by positivity)
  have e : 4718592*M ≤ C := by
    linarith only [t,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h 2) c₀.le,o]
  refine ⟨α^2/(4*4718592),C,by positivity,c₀,?_⟩
  intro c n s U Y Z
  have d := norm_pos_iff.mpr (s.no_center n)
  have z := norm_pos_iff.mpr (s.nonzero n)
  rw [Rescaling.critical_step] at Z
  have g := mul_le_mul_of_nonneg_right Y z.le
  have V := F s.exceptional_mem.2 U
  obtain ⟨i,X⟩ := small s V le_rfl (by linarith only [g,mul_le_mul_of_nonneg_right Z d.le])
  have r := X.mass
  have H := X.slope
  rw [mul_pow] at r H
  refine ⟨i,X.time,?_,?_,?_,?_,X.loss⟩
  · rw [Rescaling.critical_step]
    linarith only [X.point,g,mul_le_mul_of_nonneg_right e (mul_pos (sq_pos_of_pos d) z).le,
      mul_pos o (mul_pos (sq_pos_of_pos d) z)]
  · apply lt_of_mul_lt_mul_left _ (mul_pos (sq_pos_of_pos p) (sq_pos_of_pos d)).le
    linarith only [H,g,congrArg (fun x ↦ x*(‖critical n c‖^2*‖dyn c n‖)) t]
  · apply lt_of_mul_lt_mul_left _ (mul_pos (sq_pos_of_pos p) (sq_pos_of_pos d)).le
    have w := weights_pos c n
    have a := weights_pos c (n-i)
    linarith only [mul_lt_mul_of_pos_right r w,mul_le_mul_of_nonneg_right Y a.le,
      congrArg (fun x ↦ x*(‖critical n c‖^2*weights c (n-i))) t,
      mul_pos o (mul_pos (sq_pos_of_pos d) a)]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
  linarith only [r]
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
