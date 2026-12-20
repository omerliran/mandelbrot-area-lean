module

public import MandelbrotArea.RimReturnPlaneOrderedCapped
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
# One chart radius for a finite interval of powers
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

/-- Every power up to the prescribed cutoff supplies a safe chart
on one fixed disk. The cutoff is chosen after the disk. -/
public theorem safe_run (v : u ≠ 0) (p : 0 < r) (a : 0 < d) (b : 1024*r ≤ R)
    (e : r*‖o‖ ≤ R^2) (t : 1 ≤ K) (q : R + 16*(‖o‖+R) ≤ K*R)
    (i : d*K^k ≤ δ) (y₀ : δ ≤ r/128)
    (l : Lift c g y n (250*(‖u‖*R))) (j : y ∈ closedBall (u*o) (‖u‖*d))
    (w : g y ∈ closedBall (u*o) (‖u‖*d)) (h : Avoid c u (g y) n A)
    (m : (prior c y (g y) n (‖u‖*R)).card ≤ N)
    (f : Capped c u o r δ (A/2) (k*(N+1))) (s : 0 < k) :
    ∃ F, Safe c u o r (size o r) (A/2/2) (k*n) F := by
  have P := norm_pos_iff.mpr v
  have r₀ : 1024*(‖u‖*r) ≤ ‖u‖*R := by
    linarith only [mul_le_mul_of_nonneg_left b P.le]
  have E : ‖u‖*r * ‖u*o‖ ≤ (‖u‖*R)^2 := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg ‖u‖)]
  have Q : ‖u‖*R + 16*(‖u*o‖+‖u‖*R) ≤ K*(‖u‖*R) := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left q P.le]
  have D : ‖u‖*d * K^k ≤ ‖u‖*δ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left i P.le
  have U : ‖u‖*d * K^k ≤ ‖u‖*r/2 := by
    linarith only [D,mul_le_mul_of_nonneg_left y₀ P.le,mul_pos P p]
  obtain ⟨z,Z,V,W,J⟩ := backward_run (mul_pos P p) r₀ E t Q (mul_pos P a) U l j w h m
  have H := le_mul_of_one_le_right (mul_pos P a).le (one_le_pow₀ t (n:=k))
  exact f.chart p v (Nat.mul_pos s l.pos) y₀ V (closedBall_subset_closedBall D Z)
    (closedBall_subset_closedBall (H.trans D) j) W J

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
