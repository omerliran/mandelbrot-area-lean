module

public import MandelbrotArea.RimReturnPlaneMassWeak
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

/-!
# Absolute control at earlier record minima without a collision hypothesis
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

/-- No noncoverage or collision assumption. At a prior record on a
sufficiently large relative scale, either the velocity itself or the
difference between the velocity and the rate is small. -/
public theorem minimum (b : 1 ≤ B) (e : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h < k → (∀ j ≤ h, ‖critical h c‖ ≤ ‖critical j c‖) →
      A*‖critical k c‖ < ‖critical h c‖ →
      ‖critical k c‖^2*‖velocity c h‖ ≤ ε*weights c k ∨
        (1 ≤ ‖dyn c (h+1)‖ ∧
          ‖critical k c‖^2*‖velocity c h-rate c h‖ ≤ ε*weights c k) := by
  obtain ⟨K,d,H⟩ := univalent_budget
  let T := max 1 ((256+K)/ε)
  have t : 1 ≤ T := le_max_left ..
  have o := one_pos.trans_le t
  have q : 256+K ≤ T*ε := (div_le_iff₀ e).mp (le_max_right ..)
  obtain ⟨A,v,F⟩ := split b t
  refine ⟨max A T,v.trans (le_max_left ..),?_⟩
  intro c k h s U l m Z
  have W := weights_pos c k
  have f := norm_nonneg (critical k c)
  have R := norm_pos_iff.mpr (s.no_center k)
  have j := mul_le_mul_of_nonneg_right q W.le
  have X : 256*weights c k ≤ T*(ε*weights c k) := by
    linarith only [j,mul_pos (one_pos.trans_le d) W]
  rcases le_total ‖dyn c (h+1)‖ 1 with y|y
  · left
    apply le_of_mul_le_mul_left _ o
    have J := weak s l.le o ((mul_le_mul_of_nonneg_right (le_max_right ..) f).trans Z.le) y
    have V := mul_le_mul_of_nonneg_right (le_self_pow₀ t (by decide : 2 ≠ 0))
      (show 0 ≤ ‖critical k c‖^2*‖velocity c h‖ by positivity)
    linarith only [W,X,J,V]
  rcases F s U l m ((mul_le_mul_of_nonneg_right (le_max_left ..) f).trans_lt Z) with a|⟨a,j₀⟩
  · left
    have V := mul_le_mul a (partialSum_le (a:=c) (Nat.succ_le_succ l.le))
      (norm_nonneg _) (by positivity)
    apply le_of_mul_le_mul_left _ o
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (s.no_center h))
    linarith only [V,mul_le_mul_of_nonneg_left X (norm_nonneg (critical h c)),
      congrArg (T*‖critical k c‖^2 * ·) (reaction_product s h)]
  right
  refine ⟨y,le_of_mul_le_mul_left ?_ o⟩
  linarith only [H s l.le (mul_pos o (sq_pos_of_pos R)) a j₀,j]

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
