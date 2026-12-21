module

public import MandelbrotArea.RimReturnPlaneRootStrict
public import MandelbrotArea.RimReturnGapRingExtract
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
# Expansion on a sphere surrounding a preimage in an empty annulus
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

/-- On an injective branch with an inner root, all points on the
specified intermediate sphere have large relative image. -/
public lemma cross_cost (J : Rescaling.Branch c n j B d) (p : 0 < δ) (l : δ ≤ 1)
    (m : 1 ≤ K) (v : 8*(K+1) ≤ B*δ) (E : dist z c = δ*d) :
    K*‖critical j c‖ < ‖(quad c)^[j] z‖ := by
  have a := J.positive
  have t := J.large
  have G : AnalyticOnNhd ℂ ((quad c)^[j]) (ball c (B*d)) :=
    (iterate_entire c j).mono (subset_univ _)
  obtain ⟨w,h,e⟩ := J.zero
  have o : 8*dist w c < B*d := by
    linarith only [a,e,mul_le_mul_of_nonneg_right t a.le,
      mul_le_mul_of_nonneg_right t (dist_nonneg (x:=w) (y:=c))]
  have g := (physical_growth G J.univalent o).1
  rw [h,← critical_eq,dist_zero_left] at g
  have U : z ∈ ball c (B*d) := by
    rw [mem_ball,E]
    exact mul_lt_mul_of_pos_right (by linarith only [t,l]) a
  have V : ball c (δ*d) ⊆ ball c (B*d) := ball_subset_ball (by
    exact mul_le_mul_of_nonneg_right (by linarith only [l,t]) a.le)
  have D : 0 < ‖deriv ((quad c)^[j]) c‖ :=
    norm_pos_iff.mpr (J.univalent.deriv_ne_zero isOpen_ball (mem_ball_self
      (mul_pos (by linarith only [t]) a)) (G _ (mem_ball_self (mul_pos (by linarith only [t]) a))))
  have W : δ*d*‖deriv ((quad c)^[j]) c‖/4 ≤
      dist ((quad c)^[j] z) ((quad c)^[j] c) := by
    by_contra! F
    obtain ⟨y,r,X⟩ := koebe_quarter' (G.mono V) (J.univalent.mono V) (mem_ball.mpr F)
    exact (mem_ball.mp r).ne ((J.univalent (V r) U X) ▸ E)
  rw [← critical_eq,dist_eq_norm] at W
  have Y : (K+1)*‖critical j c‖ < δ*d*‖deriv ((quad c)^[j]) c‖/4 := by
    apply (mul_le_mul_of_nonneg_left g (by linarith only [m] : 0 ≤ K+1)).trans_lt
    have y : 8*(K+1)*dist w c < δ*d := by
      linarith only [mul_le_mul_of_nonneg_right v (dist_nonneg (x:=w) (y:=c)),
        mul_lt_mul_of_pos_left e p]
    linarith only [mul_lt_mul_of_pos_right y D]
  linarith only [W,Y,norm_sub_le ((quad c)^[j] z) (critical j c)]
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
