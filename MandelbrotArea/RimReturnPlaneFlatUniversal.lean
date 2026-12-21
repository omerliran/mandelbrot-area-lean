module

public import MandelbrotArea.RimReturnPlaneFlatSmall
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
# Vanishing of the logarithmic rate difference in both cases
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

/-- No expansion hypothesis and no rate assumption. This includes the
parabolic and expanding possibilities for the limiting multiplier. -/
public theorem all_rates (L : Ultrafilter ι) (s : InfiniteReturns c) (h : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η)
    (W : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    Tendsto (fun v ↦ proximity c (κ₀ v)*‖rate c (I₀ v)-rate c (J₁ v)‖)
      (L:Filter ι) (𝓝 0) := by
  obtain ⟨a,u,V,Z⟩ := ExpansionGap.slope_limit L s b t p W
  rcases u.eq_or_lt with g|g
  · apply Revisit.neutral_rate L s h b t p W
    rw [g]
    apply V.norm.congr'
    filter_upwards [W 1 one_pos] with i q
    have F := dyn_add c (I₀ i) (J₁ i-I₀ i)
    rw [Nat.sub_add_cancel q.2.first.le] at F
    rw [F,mul_div_cancel_right₀ _ (s.nonzero _)]
  obtain ⟨A,r,y⟩ := exists_between g
  have v : ∀ᶠ i in (L:Filter ι), A*‖dyn c (I₀ i)‖ ≤ ‖dyn c (J₁ i)‖ := by
    filter_upwards [V.norm.eventually (le_mem_nhds y)] with i q
    rwa [norm_div,le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))] at q
  have i₀ := expanding_rates (ν₀:=I₀) s h b t p r W v t p
    ((W 1 one_pos).mono fun _ q ↦ ⟨q.2.first.le.trans q.2.last,q.2.bounded,q.2.strong⟩)
  have j₀ := expanding_rates (ν₀:=J₁) s h b t p r W v t p (by
    filter_upwards [W 1 one_pos,Z.norm.eventually (le_mem_nhds g)] with i q H
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _)),one_mul] at H
    exact ⟨q.2.last,q.2.next,q.2.strong.trans H⟩)
  have d := i₀.add j₀
  rw [zero_add] at d
  apply squeeze_zero' _ _ d
  · exact Eventually.of_forall fun i ↦ mul_nonneg (proximity_pos s.exceptional_mem.2 _).le
      (norm_nonneg _)
  exact Eventually.of_forall fun i ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (proximity_pos s.exceptional_mem.2 _).le

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
