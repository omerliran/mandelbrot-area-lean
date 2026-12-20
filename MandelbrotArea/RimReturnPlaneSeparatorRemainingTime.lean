module

public import MandelbrotArea.RimReturnPlaneSeparatorNear
public import MandelbrotArea.RimReturnPlaneDuoShadow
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
# The remaining time measured from a weak visit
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

/-- The time left after a strong visit is bounded in terms of the
time of the weak visit, even if the weak visit is much earlier. -/
public theorem remaining_time (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, ∃ θ : ℝ, 0 < θ ∧
    ∀ {k i j : ℕ}, Shielded c k B → i ≤ k → j ≤ k →
      ‖critical j c‖ ≤ T*‖critical k c‖ → η ≤ ‖dyn c (j+1)‖ →
      dist (critical i c) (critical j c) ≤ d*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
      N*(k-j) < i+1 := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  let d := min 1 ((1/16)*η/(16*T*A)/2)
  have g : 0 < d := by unfold d; positivity
  obtain ⟨_,_,G⟩ := weak_zeros s b (show 1 ≤ T+1 by linarith only [t]) g
  refine ⟨d,g,?_⟩
  intro N
  obtain ⟨θ,o,H⟩ := G N
  refine ⟨θ,o,?_⟩
  intro k i j y I J X E W V
  by_cases h : N = 0
  · simp [h]
  have R := norm_pos_iff.mpr (s.no_center k)
  have l : ‖critical i c‖ ≤ (T+1)*‖critical k c‖ := by
    rw [dist_eq_norm] at W
    linarith only [norm_sub_norm_le (critical i c) (critical j c),W,X,
      mul_le_mul_of_nonneg_right (show d ≤ 1 from min_le_left ..) R.le]
  obtain ⟨m,_,L,x,P,D,_⟩ := H y I l V
  have w : dist x (critical j c) / ‖critical k c‖ ≤ (1/16)*η/(16*T*A) := by
    rw [div_le_iff₀ R]
    linarith only [dist_triangle x (critical i c) (critical j c),D,W,
      mul_le_mul_of_nonneg_right (show d ≤ (1/16)*η/(16*T*A)/2 from min_le_right ..) R.le]
  have Ω := F s y (norm_nonneg _)
  obtain ⟨z,Z,U⟩ := lift_point t a (by norm_num : (0:ℝ)<1/16)
    (by norm_num) Ω J E (by rwa [Moment.point,norm_div,div_le_iff₀ R]) w
  have Y : k-j < m+1 := by
    by_contra! q
    apply Ω.clear.avoids (m+1+j) (by omega) z
      (ball_subset_ball (by linarith only [Ω.clear.pos]) Z)
    rw [iterate_add_apply,U,P]
  exact (Nat.mul_lt_mul_of_pos_left Y (Nat.pos_of_ne_zero h)).trans_le L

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
