module

public import MandelbrotArea.RimReturnPlaneSeparatorComparable
public import MandelbrotArea.RimReturnPlaneSeparatorControlledDrop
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
# A fixed choice of short-period thresholds for all delays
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

/-- The size and derivative thresholds for selecting periods do not
depend on N, the size of the distance drop or the parameter. -/
public theorem stable (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧
    ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → ∀ N : ℕ, 0 < N →
      ∀ {δ : ℝ}, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ {i n : ℕ}, Shielded c k B → i < k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → i ≤ n → k-i ≤ n+1 →
        (1+δ)*proximity c k ≤ proximity c n →
        ∃ m < k-i, N*(m+1) < k-i ∧ ‖critical m c‖ ≤ A*‖critical k c‖ ∧
          η ≤ ‖dyn c (m+1)‖ := by
  obtain ⟨A,η,a,e,H⟩ := compare_visits b t
  obtain ⟨K,κ₁,o,q,G⟩ := common_time b (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨max A K,min η κ₁,a.trans (le_max_left ..),lt_min e q,?_⟩
  intro c s f N u δ p
  obtain ⟨C,d,C₀,_,L⟩ := H N u
  obtain ⟨D,θ,_,r,F⟩ := G (N+1)
  filter_upwards [controlled_drop s f b t p (one_pos.trans_le C₀) r one_pos] with k V
  intro i n y I X J M₀ P
  by_contra! h
  have S := norm_nonneg (critical k c)
  have R : ∀ m < k-i, ‖critical m c‖ ≤ max A K*‖critical k c‖ →
      min η κ₁ ≤ ‖dyn c (m+1)‖ → k-i ≤ N*(m+1) := by
    intro m m₀ x z
    exact le_of_not_gt fun g ↦ (h m m₀ g x).not_ge z
  have E := L s y I le_rfl X (le_mul_of_one_le_left S t) (fun m m₀ x z ↦
    R _ m₀ (x.trans (mul_le_mul_of_nonneg_right (le_max_left ..) S))
      ((min_le_left ..).trans z))
  obtain ⟨j,l,U,W⟩ := V y I X J M₀ P E.2.2
  have Y : ‖critical j c‖ ≤ 2*‖critical k c‖ := by
    rw [dist_eq_norm] at U
    linarith only [U,norm_sub_norm_le (critical j c) (critical k c)]
  obtain ⟨Z,B₁,H₁,_⟩ := F s y (by omega) Y W.le
  let m := first_strong c k K κ₁
  change (N+1)*(m+1) ≤ j+1 at Z
  rw [Nat.add_mul,one_mul] at Z
  have v := R m (by omega) (B₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) S))
    ((min_le_right ..).trans H₁)
  omega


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
