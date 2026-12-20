module

public import MandelbrotArea.RimReturnPlaneSeparatorGrowing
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
# Control of the return derivative on the parameter disk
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

namespace GuardedLag
open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model)
variable {σ₁ : ι → ℂ}

/-- An upper slope bound on the whole smaller parameter disk. -/
public theorem upper_slope (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      l (𝓝 1))
    (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∀ᶠ v in l, ∀ a ∈ closedBall c (α*proximity c (κ₀ v)),
      ‖deriv ((quad a)^[J₁ v-I₀ v]) (critical (I₀ v) a)‖ ≤ 1+ε := by
  let d := ε/(ε+2)
  have o : 0 < d := by unfold d; positivity
  have g : 0 < 1-d := sub_pos.mpr ((div_lt_one (by positivity : 0 < ε+2)).mpr
    (by linarith only))
  have y : (1+ε)*(1-d) = 1+d := by unfold d; field_simp; ring
  have F := (w.neutral_power s Z 1).inv₀ (by norm_num)
  simp only [pow_one,inv_one,← norm_inv,inv_div] at F
  obtain ⟨β₁,r,v⟩ := exists_between q
  filter_upwards [F.eventually (gt_mem_nhds (show 1 < 1+d/2 by linarith only [o])),
    w.phase_flat s Z p q (half_pos o),w.flat s p q o,w.step,
    w.room _ (p.trans r) v 1] with n W E L S G a h
  have V := E _ h
  rw [← model_dyn,← model_dyn,dist_comm,dist_eq_norm] at V
  have U : ‖model (J₁ n) a / model (I₀ n) a‖ ≤ 1+d := by
    linarith only [V,W,norm_sub_norm_le (model (J₁ n) a / model (I₀ n) a)
      (model (J₁ n) c / model (I₀ n) c)]
  have X := L a h
  rw [dist_comm,dist_eq_norm] at X
  have R : 1-d ≤ ‖relativeMap a (I₀ n) (J₁ n) 1‖ := by
    have H := norm_sub_norm_le (1:ℂ) (σ₁ n * relativeMap a (I₀ n) (J₁ n) 1)
    rw [norm_one,norm_mul,unit_sign S.2,one_mul] at H
    linarith only [X,H]
  have A := (slice_core s (κ₀ n) r).inside h
  have T₀ := S.1
  have J : I₀ n ≤ I₀ n+1*(J₁ n-I₀ n) := by omega
  rw [model_lag T₀.le (G a A _ (Nat.lt_succ_of_le J)),mul_div_cancel_right₀ _
      (model_clear G A J),norm_mul] at U
  apply le_of_mul_le_mul_right _ g
  rw [y]
  exact (mul_le_mul_of_nonneg_left R (norm_nonneg _)).trans U

end GuardedLag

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
