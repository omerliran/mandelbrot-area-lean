module

public import MandelbrotArea.RimReturnPlaneSeparatorMatchedModel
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
# Constancy on the disk of the ratio of the two dynamical derivatives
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
variable {σ₁ : ι → ℂ}

open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model model_analytic)
public lemma forward (x y : ℂ) (h : 3/4 < ‖x‖) (u : 0 < ε)
    (V : dist x y < min (1/4) (ε/4)) :
    dist x⁻¹ y⁻¹ < ε := by
  have A := V.trans_le (min_le_left ..)
  have B₁ := V.trans_le (min_le_right ..)
  have I := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right] at I
  have X : 1/2 < ‖x‖ := by linarith only [h]
  have Y : 1/2 < ‖y‖ := by linarith only [A,h,I]
  have X₁ := lt_trans (by norm_num : (0:ℝ)<1/2) X
  have Y₁ := lt_trans (by norm_num : (0:ℝ)<1/2) Y
  rw [dist_inv_inv₀ (norm_pos_iff.mp X₁) (norm_pos_iff.mp Y₁),
    div_lt_iff₀ (mul_pos X₁ Y₁)]
  linarith only [B₁,mul_le_mul_of_nonneg_left
    (mul_le_mul X.le Y.le (by norm_num) X₁.le) u.le]

public lemma model_dyn (i j : ℕ) (a : ℂ) :
    model j a / model i a = dyn a (j+1) / dyn a (i+1) := by
  have p (h : ℕ) : dyn a (h+1) = 2*model h a := by
    rw [dyn_succ,model];ring
  rw [p,p,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

public theorem phase_flat (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      l (𝓝 1))
    (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∀ᶠ v in l, ∀ a ∈ closedBall c (α*proximity c (κ₀ v)),
      dist (dyn c (J₁ v + 1) / dyn c (I₀ v + 1))
        (dyn a (J₁ v + 1) / dyn a (I₀ v + 1)) < ε := by
  have D := w.neutral_power s Z 1
  simp only [pow_one] at D
  have X := D.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num))
  filter_upwards [X,w.inverse_flat s Z p q
    (show 0 < min (1/4) (ε/4) by positivity)] with v d H a h
  have V := forward _ _ d u (H _ h)
  rwa [inv_div,inv_div,model_dyn,model_dyn] at V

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
