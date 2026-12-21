module

public import MandelbrotArea.RimReturnPlanePivotEntry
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
# A uniform estimate for all inverse orbit positions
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
namespace Pivot
open Revisit

/-- Uniform lower scale for the entire orbit. -/
public lemma floor (s : InfiniteReturns c) (b : 1 ≤ B) (U : Shielded c k B)
    (I : i ≤ k) : ‖critical k c‖ ≤ (B*scaleCost)*‖critical i c‖ := by
  obtain ⟨x,⟨j,l,g⟩,D⟩ := first_root s.exceptional_mem.2 i
  have W := one_le_mul_of_one_le_of_one_le b Rescaling.Span.scale_one
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans W) (norm_nonneg _))
  rw [mul_pow]
  refine (U j (l.trans I) x g).trans ((mul_le_mul_of_nonneg_left D
    (zero_le_one.trans b)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ W (by decide : 2 ≠ 0)) (sq_nonneg _)

/-- An elementary comparison using a larger reference. -/
public lemma invert {w₀ : ℂ} (x₀ : x ≠ 0) (p : 0 < r) (j : r ≤ ‖x‖)
    (m : r ≤ C*‖z‖) (q : 0 < ε) (e : ε ≤ 1/2)
    (w : ‖y-x‖ ≤ ε*‖x‖) (a : ‖y/w₀-x/z‖ ≤ ε) :
    r*‖w₀⁻¹-z⁻¹‖ ≤ 2*(1+C)*ε := by
  have o : z ≠ 0 := by
    intro f
    rw [f,norm_zero,mul_zero] at m
    exact p.not_ge m
  have V : ‖x‖ ≤ 2*‖y‖ := by
    linarith only [norm_sub_norm_le x y,norm_sub_rev x y,w,
      mul_le_mul_of_nonneg_right e (norm_nonneg x)]
  have E : y*(w₀⁻¹-z⁻¹) = y/w₀-x/z-(y-x)/z := by
    simp only [div_eq_mul_inv];ring
  have J := norm_sub_le (y/w₀-x/z) ((y-x)/z)
  rw [← E,norm_mul,norm_div (y-x)] at J
  have U : r*‖y-x‖/‖z‖ ≤ C*ε*‖x‖ := by
    rw [div_le_iff₀ (norm_pos_iff.mpr o)]
    linarith only [mul_le_mul_of_nonneg_left w p.le,
      mul_le_mul_of_nonneg_right m (mul_nonneg q.le (norm_nonneg x))]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr x₀)
  rw [mul_div_assoc] at U
  linarith only [mul_le_mul_of_nonneg_left J p.le,U,
    mul_le_mul_of_nonneg_left a p.le,mul_le_mul_of_nonneg_right j q.le,
    mul_le_mul_of_nonneg_right V (mul_nonneg p.le (norm_nonneg (w₀⁻¹-z⁻¹)))]
end Pivot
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
