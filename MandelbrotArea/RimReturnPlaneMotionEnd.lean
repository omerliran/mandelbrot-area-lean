module

public import MandelbrotArea.RimReturnPlaneMotionRetainDistance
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
# Restarting the estimate from the second visit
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
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- The second visit itself serves as the shielded time. -/
public theorem second_end (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (J₁ v) (T^2*B) ∧
      Revisit c (J₁ v) (I₀ v) (J₁ v) A η ε := by
  obtain ⟨A,p,F⟩ := FlightWindow.source b₀
  have U := one_pos.trans_le p
  refine ⟨T*A,one_le_mul_of_one_le_of_one_le t p,?_⟩
  intro ε q
  filter_upwards [w _ (div_pos q U)] with v h
  have Ω := F s h.1 (norm_nonneg _)
  have z := h.2
  have K := Ω.earlier _ z.last
  rw [Ω.final] at K
  have a := norm_pos_iff.mpr (s.no_center (κ₀ v))
  have b := norm_pos_iff.mpr (s.no_center (J₁ v))
  have H := z.next
  rw [Moment.point,norm_div,div_le_iff₀ a] at H
  refine ⟨?_,z.first,le_rfl,z.strong,?_,?_,?_⟩
  · intro i f x o
    apply (pow_le_pow_left₀ (norm_nonneg _) H 2).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.1 i (f.trans z.last) x o) (sq_nonneg _)
  · have v := z.bounded
    rw [Moment.point,norm_div,div_le_iff₀ a] at v
    rw [Moment.point,norm_div,div_le_iff₀ b,mul_assoc]
    exact v.trans (mul_le_mul_of_nonneg_left K (zero_le_one.trans t))
  · rw [Moment.point,div_self (s.no_center _),norm_one]
    exact one_le_mul_of_one_le_of_one_le t p
  have g := z.gap
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ a] at g
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ b]
  apply g.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ U]
  linarith only [mul_le_mul_of_nonneg_left K q.le]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
