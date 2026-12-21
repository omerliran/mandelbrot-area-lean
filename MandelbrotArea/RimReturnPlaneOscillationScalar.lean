module

public import MandelbrotArea.RimReturnPlaneOscillationQuiet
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

import Mathlib.Analysis.Complex.Liouville
/-!
# Expansion and a shared slope force a signed gap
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
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}

/-- The small changes of the dynamical derivatives preserve at
least half of the original expansion gap. -/
public lemma maintain (p : 0 < γ) (u : γ ≤ 1)
    (g : (1+γ)*‖x‖ ≤ ‖y‖)
    (h : ‖z-x‖ ≤ γ/16*‖x‖) (k : ‖w-y‖ ≤ γ/16*‖y‖) :
    (1+γ/2)*‖z‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 2*‖y‖ := by
  have J : ‖z‖ ≤ (1+γ/16)*‖x‖ := by linarith only [h,norm_sub_norm_le z x]
  have Y : 0 < 1-γ/16 := by linarith only [u]
  have Z : (1+γ/2)*(1+γ/16) ≤ (1-γ/16)*(1+γ) := by
    linarith only [p,mul_le_mul_of_nonneg_right u p.le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ 1+γ/2),
      mul_le_mul_of_nonneg_right Z (norm_nonneg x),mul_le_mul_of_nonneg_left g Y.le,
      k,norm_sub_norm_le y w,norm_sub_rev y w]
  linarith only [k,norm_sub_norm_le w y,mul_le_mul_of_nonneg_right u (norm_nonneg y),norm_nonneg y]

/-- Compare the exact sums at a point of large common slope. -/
public lemma split (p : 0 < γ) (v : γ ≤ 1) (o : 0 < r)
    (b : 1 ≤ A) (y : 0 < R)
    (h : dyn a i ≠ 0) (w : dyn a j ≠ 0)
    (q : (1+γ/2)*‖dyn a i‖ ≤ ‖dyn a j‖)
    (Z : r*‖dyn a j‖ ≤ 2*A)
    (e : η*r < R*‖deriv (critical j) a‖)
    (g : R*‖deriv (critical j) a-deriv (critical i) a‖ ≤ γ*η/8*r) :
    η/(2*A)*r^2 < R*‖partialSum a (j+1)‖ ∧
    (1+γ/4)*‖partialSum a (j+1)‖ ≤ ‖partialSum a (i+1)‖ := by
  have j₀ := one_pos.trans_le b
  have V : (1-γ/8)*‖deriv (critical j) a‖ ≤ ‖deriv (critical i) a‖ := by
    apply le_of_mul_le_mul_left _ y
    linarith only [mul_lt_mul_of_pos_left e p,g,mul_le_mul_of_nonneg_left
      (norm_sub_norm_le (deriv (critical j) a) (deriv (critical i) a)) y.le]
  rw [product w] at e V
  rw [product h] at V
  constructor
  · rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 2*A)]
    linarith only [mul_lt_mul_of_pos_left e o,mul_le_mul_of_nonneg_right Z
      (show 0 ≤ R*‖partialSum a (j+1)‖ by positivity)]
  have F : (1+γ/4)*‖dyn a i‖ ≤ (1-γ/8)*‖dyn a j‖ := by
    have J : 1+γ/4 ≤ (1-γ/8)*(1+γ/2) := by
      linarith only [p,mul_le_mul_of_nonneg_right v p.le]
    linarith only [mul_le_mul_of_nonneg_right J (norm_nonneg (dyn a i)),
      mul_le_mul_of_nonneg_left q (by linarith only [v] : 0 ≤ 1-γ/8)]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  linarith only [V,mul_le_mul_of_nonneg_right F (norm_nonneg (partialSum a (j+1)))]
end Oscillation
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
