module

public import MandelbrotArea.RimReturnPlaneOscillationOmit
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
# Retaining a positive fraction of the signed change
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
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

/-- A subcollection with a large signed change and a relative
change at each individual term. -/
@[expose] public def selected (c a : ℂ) (k : ℕ) (I : Finset ℕ) (F : Finset ℂ)
    (r η : ℝ) : Prop :=
  ∃ J ⊆ I, η*weights c k < ‖∑ n ∈ J, jump c a n‖ ∧
    η*weights c k < ∑ n ∈ J, ‖dyn c n‖⁻¹ ∧
    ∀ n ∈ J, η*‖dyn c n‖⁻¹ < ‖jump c a n‖ ∧ ∀ x ∈ F, r < dist (critical n c) x

public lemma select (e : 0 < η) (U : ∀ n ∈ I₁, n ≤ k)
    (H : ∀ I : Finset ℕ, (∀ n ∈ I, n ≤ k ∧ ∃ x ∈ A₀, dist (critical n c) x ≤ r) →
        (∑ n ∈ I, ‖dyn c n‖⁻¹) ≤ η*weights c k)
    (D : ∀ n ≤ k, dyn a n ≠ 0 ∧ ‖jump c a n‖ ≤ ‖dyn c n‖⁻¹)
    (M : 4*η*weights c k < ‖∑ n ∈ I₁, jump c a n‖) :
    selected c a k I₁ A₀ r η := by
  let P := fun n ↦ ∃ x ∈ A₀, dist (critical n c) x ≤ r
  let Q := fun n ↦ ‖jump c a n‖ ≤ η*‖dyn c n‖⁻¹
  let S := I₁.filter fun n ↦ ¬P n
  let J := S.filter fun n ↦ ¬Q n
  have V : S ⊆ I₁ := Finset.filter_subset ..
  have A : ‖∑ n ∈ I₁ with P n, jump c a n‖ ≤ η*weights c k := by
    apply (norm_sum_le ..).trans
    apply le_trans _ (H (I₁.filter P) (by
      intro n t
      obtain ⟨h,g⟩ := Finset.mem_filter.mp t
      exact ⟨U _ h,g⟩))
    exact Finset.sum_le_sum fun n h ↦ (D _ (U _ (Finset.mem_filter.mp h).1)).2
  have B₀ : ‖∑ n ∈ S with Q n, jump c a n‖ ≤ η*weights c k := by
    apply (norm_sum_le ..).trans
    have L := Finset.sum_le_sum (s:=S.filter Q)
      (f:=fun n ↦ ‖jump c a n‖) (g:=fun n ↦ η*‖dyn c n‖⁻¹)
      (fun _ h ↦ (Finset.mem_filter.mp h).2)
    rw [← Finset.mul_sum] at L
    apply L.trans
    apply mul_le_mul_of_nonneg_left _ e.le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n h
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (U _ (V (Finset.mem_filter.mp h).1)))
    intros
    positivity
  have W : η*weights c k < ‖∑ n ∈ J, jump c a n‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not I₁ P] at M
    change _ < ‖_ + ∑ n ∈ S, jump c a n‖ at M
    rw [← Finset.sum_filter_add_sum_filter_not S Q] at M
    have C := M.trans_le (norm_add_le _ _)
    have K := C.trans_le (add_le_add A ((norm_add_le _ _).trans (add_le_add B₀ le_rfl)))
    linarith only [K,mul_pos e (weights_pos c k)]
  have T₀ : J ⊆ I₁ := (Finset.filter_subset ..).trans V
  refine ⟨J,T₀,W,W.trans_le ((norm_sum_le ..).trans
    (Finset.sum_le_sum fun n h ↦ (D _ (U _ (T₀ h))).2)),?_⟩
  intro n h
  obtain ⟨l,q⟩ := Finset.mem_filter.mp h
  exact ⟨lt_of_not_ge q,fun x X ↦ lt_of_not_ge fun g ↦
    (Finset.mem_filter.mp l).2 ⟨x,X,g⟩⟩
end Oscillation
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
