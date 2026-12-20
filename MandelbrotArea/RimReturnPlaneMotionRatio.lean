module

public import MandelbrotArea.RimReturnPlaneMotionVisible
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
# Normality of normalized visits on the parameter disk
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
/-- On any compact fraction of a parameter disk without centers,
a small end value divided by any earlier orbit value stays bounded. -/
public theorem ratio_bound (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T)
    (g : Shielded c k B) (l : i ≤ k) (m : j ≤ k) (p : ‖Moment.point c k j‖ ≤ T)
    (v : 0 < R) (w : Schottky.clear c R (k+1))
    (u : 0 < D) (d : r+D ≤ R) (h : 1 ≤ H) (y : r ≤ H*D) (q : dist x c + D ≤ r) :
    ‖critical j x / critical i x‖ ≤ ratioBound H (T^2*B) * Span.thickness H + 1 := by
  obtain ⟨Y,G⟩ := Span.nearest v w
  have W := norm_pos_iff.mpr (s.no_center k)
  rw [Moment.point,norm_div,div_le_iff₀ W] at p
  have C : 1 ≤ T^2*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b₀
  have L : ‖critical j c‖^2 ≤ T^2*B*dist (Y c) c := by
    obtain ⟨a,u₀,X⟩ := G.member
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) p 2)
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (g _ u₀ _ X) (sq_nonneg _)
  have z := G.moved s.exceptional_mem.2 u d h y q m C L
  have F : x ∈ ball c r := mem_ball.mpr (by linarith only [q,u])
  have E := G.uniform s.exceptional_mem.2 u d h y F l
  have r₀ := one_pos.trans_le (ratio_one h C)
  have A := z.trans (mul_le_mul_of_nonneg_left E r₀.le)
  have n : critical i x ≠ 0 := w _ (ball_subset_ball (by linarith only [u,d] : r ≤ R) F)
    _ (Nat.lt_succ_of_le l)
  have J := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr n)
  rw [← mul_assoc] at A
  have X : ‖critical j x / critical i x‖ ^ 2 ≤ ratioBound H (T^2*B) * Span.thickness H := by
    rw [norm_div,div_pow,div_le_iff₀ J]
    exact A
  nlinarith only [X,sq_nonneg (‖critical j x / critical i x‖ - 1/2)]

public lemma ratio_analytic (w : Schottky.clear c R (k+1)) (l : i ≤ k) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ critical j x / critical i x) (ball c R) := by
  intro x y
  exact ((critical_entire j).analyticAt x).div ((critical_entire i).analyticAt x)
    (w _ y i (Nat.lt_succ_of_le l))

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
