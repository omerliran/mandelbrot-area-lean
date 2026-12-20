module

public import MandelbrotArea.RimReturnPlaneSeparatorCommonPeriod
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
# A common short neutral period forced by a distance drop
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

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- A drop across any two comparable visits forces a near-neutral period
at one end. Only unbounded growth can avoid the conclusion at the final end. -/
public theorem common_drop (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ α κ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
    ∀ {δ β ε C : ℝ}, 0 < δ → 0 < β → β < 1 → 0 < ε → 0 < C → ∀ N : ℕ,
      ∀ᶠ k : ℕ in atTop, ∀ {i n : ℕ}, Shielded c k B → i < k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → i ≤ n → k-i ≤ n+1 →
        (1+δ)*proximity c k ≤ proximity c n →
        (C*‖dyn c (i+1)‖ < ‖dyn c (k+1)‖ ∧ CommonPeriod c i (k-i) N α κ β ε) ∨
          CommonPeriod c k (k-i) N α κ β ε := by
  have t₀ := one_le_pow₀ t (n:=2)
  have b₀ := one_le_mul_of_one_le_of_one_le t₀ b
  obtain ⟨ρ,r,r₀,F⟩ := Extension.base b
  obtain ⟨α,κ,o,d,e,v,V⟩ := last_near s f b₀
  refine ⟨α,κ,o,d,e,v,?_⟩
  intro δ β ε C p g q u w N
  obtain ⟨γ,G,G₀,G₁,G₂⟩ := reserve p g q
  obtain ⟨θ,θ₀,L⟩ := V G₀ G₁ u N
  let a := min θ ε
  have h : 0 < a := lt_min θ₀ u
  have h₀ := mul_pos h r
  have h₁ : a*ρ ≤ a := mul_le_of_le_one_right h.le r₀
  have U : a ≤ θ := min_le_left ..
  have P : a ≤ ε := min_le_right ..
  filter_upwards [either_copy s f b t p h₀ (N+1),early_copy s f b t p w h₀ (N+1)]
    with k H Z
  intro i n y I X J M₀ D
  by_cases Y : ∃ j < k-i, (N+1)*(j+1) ≤ k-i ∧ ‖dyn c (j+1)‖ ≤ a*ρ ∧
      dist (critical j c) (critical k c) ≤ a*ρ*‖critical k c‖
  · obtain ⟨j,m,A,H₁,H₂⟩ := Y
    have K := transfer_shield y (le_refl k)
      (le_mul_of_one_le_left (norm_nonneg _) t)
    have H₃ := H₂.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    have H₄ := H₁.trans h₁
    obtain ⟨Q,T₀,z,R⟩ := L K (show j ≤ k by omega) (H₄.trans U)
      (H₃.trans (mul_le_mul_of_nonneg_right U (norm_nonneg _)))
    have B₂ := (R j (Or.inl rfl)).2.short
    have A₀ : N*Q ≤ N*(j+1) := Nat.mul_le_mul_left N (B₂.trans (Nat.le_succ j))
    rw [Nat.succ_mul] at A
    refine Or.inr ⟨j,by omega,?_,H₄.trans P,
      H₃.trans (mul_le_mul_of_nonneg_right P (norm_nonneg _)),Q,T₀,by omega,z,?_⟩
    · rw [Nat.succ_mul]
      omega
    intro l m
    exact ⟨(R l m).1,(R l m).2.shrink s G⟩
  have Z₀ : C*‖dyn c (i+1)‖ < ‖dyn c (k+1)‖ := lt_of_not_ge fun h ↦ Y (Z y I X J M₀ D h)
  obtain ⟨j,m,A,H₁,H₂⟩ := (H y I X J M₀ D).resolve_right Y
  have K := transfer_shield y I.le X
  have H₃ : dist (critical j c) (critical i c) ≤ a*‖critical i c‖ := by
    rw [mul_assoc] at H₂
    exact H₂.trans (mul_le_mul_of_nonneg_left
      ((F s.exceptional_mem.2 y).earlier _ I.le) h.le)
  have H₄ := H₁.trans h₁
  obtain ⟨Q,T₀,z,R⟩ := L K m (H₄.trans U)
    (H₃.trans (mul_le_mul_of_nonneg_right U (norm_nonneg _)))
  refine Or.inl ⟨Z₀,j,m,A,H₄.trans P,
    H₃.trans (mul_le_mul_of_nonneg_right P (norm_nonneg _)),Q,T₀,
    cap_passes s J G₀ G₂ D (R i (Or.inr rfl)).2,z,?_⟩
  intro l m
  exact ⟨(R l m).1,(R l m).2.shrink s G⟩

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
