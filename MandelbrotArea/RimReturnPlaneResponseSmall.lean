module

public import MandelbrotArea.RimReturnPlaneResponseShrink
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
# Uniform absolute motion on weighted disks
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

/-- On a fixed weighted disk the absolute motion tends to zero,
uniformly through the given time. Each time can use its own weight.
There is no requirement on the distance to parameter centers. -/
public theorem motion (s : InfiniteReturns c) (b : 1 ≤ B) :
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ d > (0:ℝ), ∀ {k n : ℕ} {a : ℂ},
      Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      weights c n*dist a c ≤ δ*‖critical k c‖^2 →
      ‖critical n a-critical n c‖ < ε := by
  obtain ⟨K,q,G⟩ := Still.cost b
  have h := one_pos.trans_le q
  have z : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have l := one_pos.trans_le z
  refine ⟨1/(K*Real.exp 1),by positivity,?_⟩
  intro ε e
  obtain ⟨d,p,H⟩ := shrink s b e
  refine ⟨d,p,?_⟩
  intro k n a U Y I D
  have L : K*weights c n*dist a c*Real.exp 1 ≤ ‖critical k c‖^2 := by
    have X := mul_le_mul_of_nonneg_left D (mul_pos h l).le
    rw [← mul_assoc _ _ (‖critical k c‖^2),mul_one_div_cancel (mul_pos h l).ne',one_mul] at X
    linarith only [X]
  have J : K*weights c n*dist a c ≤ 1*‖critical k c‖^2 := by
    rw [one_mul]
    exact (le_mul_of_one_le_right (mul_nonneg (mul_pos h (weights_pos c n)).le dist_nonneg) z).trans L
  exact (G s U I (fun _ j ↦ partialSum_le (Nat.succ_le_succ j)) J L).trans_lt
    ((mul_le_mul_of_nonneg_right L (norm_nonneg _)).trans_lt (H U Y I))

public lemma back (a : ℂ) (h : ‖a‖ ≤ 3) (l : i ≤ j) (J : ‖critical j a‖ ≤ 4) :
    ‖critical i a‖ ≤ 4 := by
  by_contra! M
  apply J.not_gt
  clear J
  induction j, l using Nat.le_induction with
  | base => exact M
  | succ n _ ih =>
    change 4 < ‖critical n a ^ 2 + a‖
    have Y := norm_sub_norm_le (critical n a ^ 2) (-a)
    rw [sub_neg_eq_add,norm_neg,norm_pow] at Y
    linarith only [Y,h,pow_lt_pow_left₀ ih (by norm_num) (by norm_num : (2:ℕ) ≠ 0)]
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
