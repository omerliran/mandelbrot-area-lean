module

public import MandelbrotArea.RimReturnPlaneSeparatorInverseWindow
public import MandelbrotArea.RimReturnPlaneSeparatorUpperCompare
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
# Uniform two-sided derivative estimates for comparable visits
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- Fix the admissible strong periods before choosing the number of passes. -/
public theorem compare_visits (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ C d : ℝ, 1 ≤ C ∧ 0 < d ∧
      ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      (∀ m < j-i, ‖critical m c‖ ≤ A*‖critical k c‖ → η ≤ ‖dyn c (m+1)‖ →
        j-i ≤ N*(m+1)) →
      Backward.Inverse c (critical j c) (critical i c) (j-i) (d*‖critical k c‖) ∧
      ‖dyn c (i+1)‖ ≤ C*‖dyn c (j+1)‖ ∧ ‖dyn c (j+1)‖ ≤ C*‖dyn c (i+1)‖ := by
  obtain ⟨A,η,a,e,H⟩ := protection b t
  obtain ⟨K,κ₁,o,q,G⟩ := inverse_window b t
  obtain ⟨α,u,_,F⟩ := Extension.base b
  refine ⟨max A K,min η κ₁,a.trans (le_max_left ..),lt_min e q,?_⟩
  intro N n₀
  obtain ⟨δ,p,J⟩ := H N n₀
  obtain ⟨d,r,L⟩ := G N n₀
  obtain ⟨C,_,V⟩ := upper_compare b t p
  let D := 4*T^2/(α*d)
  let Y := max 1 (max C D)
  have v : C ≤ Y := (le_max_left ..).trans (le_max_right ..)
  have w : D ≤ Y := (le_max_right ..).trans (le_max_right ..)
  refine ⟨Y,d,le_max_left ..,r,?_⟩
  intro c k i j s y I R X Z Q
  have S := norm_nonneg (critical k c)
  have A₀ := L s y I (Nat.le_succ_of_le R) Z (fun m g h l ↦
    Q m g (h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) S))
      ((min_le_right ..).trans l))
  refine ⟨A₀,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right w (norm_nonneg _))
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos u r),mul_comm]
    exact slope_compare s I R r t u (F s.exceptional_mem.2 y) X A₀
  · apply le_trans _ (mul_le_mul_of_nonneg_right v (norm_nonneg _))
    apply V s y I R X Z
    apply J s y (I.le.trans R) X (Nat.sub_pos_of_lt I) (by omega)
    intro m l x
    by_cases P : ‖dyn c (m+1)‖ < η
    · exact Or.inl P
    exact Or.inr (Q m l (x.trans (mul_le_mul_of_nonneg_right (le_max_left ..) S))
      ((min_le_left ..).trans (le_of_not_gt P)))

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
