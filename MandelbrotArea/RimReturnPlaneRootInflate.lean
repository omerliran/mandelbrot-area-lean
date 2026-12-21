module

public import MandelbrotArea.RimReturnPlaneRootExtension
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
# A regular disk at a precritical point with arbitrary landing derivative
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- If the landing derivative is at most L, the point y has
controlled derivative and lands within half the target radius as
soon as 8 L times its displacement is below that radius. -/
public lemma inflate (e : (quad c)^[j] x = 0) (d : ‖mulAt c x j‖ ≤ L)
    (p : 0 < R) (H : ∀ i < j, R ≤ ‖critical i c‖) (m : 8*L*dist y x < R) :
    ‖(quad c)^[j] y‖ < R/2 ∧ ‖deriv ((quad c)^[j]) y‖ ≤ 16*L := by
  obtain ⟨g,h,o⟩ := land p e (fun i w ↦ by rw [dist_zero_right]; exact H i w)
  have S := h.slope Charts.center_mem
  rw [o] at S
  have U : 0 < ‖deriv g 0‖ :=
    pos_of_mul_pos_right (S.symm ▸ p) (norm_nonneg _)
  have v := (norm_nonneg _).trans d
  have B : y ∈ ball (g 0) ((1/2)*‖deriv g 0‖/4) := by
    rw [mem_ball,o]
    by_contra! Q
    have W := mul_le_mul_of_nonneg_right d U.le
    linarith only [S,m,W,mul_le_mul_of_nonneg_left Q v]
  have t : ball (0:ℂ) (1/2) ⊆ Renorm.disk := ball_subset_ball (by norm_num)
  obtain ⟨z,g₀,rfl⟩ := koebe_quarter' (h.ana.mono t) (h.inj.mono t) B
  have b := mem_ball_zero_iff.mp g₀
  have J := t g₀
  constructor
  · rw [h.solves z J,zero_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    linarith only [mul_lt_mul_of_pos_left b p]
  rw [(state c (g z) j).2.deriv]
  change ‖mulAt c (g z) j‖ ≤ 16*L
  have D := (Univalent.reverse_growth h.ana h.inj (mem_ball_zero_iff.mp J)).2
  have Q : ‖deriv g 0‖ ≤ 16 * ‖deriv g z‖ := by
    linarith only [D,mul_le_mul_of_nonneg_right b.le U.le]
  apply le_of_mul_le_mul_right _ U
  linarith only [mul_le_mul_of_nonneg_left Q (norm_nonneg (mulAt c (g z) j)),
    h.slope J,S,mul_le_mul_of_nonneg_right d U.le]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
