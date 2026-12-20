module

public import MandelbrotArea.RimReturnPlaneMotionConfined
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
# Exponential control of the first displacement inside the disk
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
variable {Y₁ : ℕ → ℂ} {Z₁ : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ → ℂ}

/-- Along a trajectory inside an expansion disk, the displacement
of the first step is bounded by a geometrically decreasing quantity. -/
public theorem first_jump (p : 0 < r) (h : Stretch f x (2*r) L M)
    (s : ∀ i, Y₁ (i+1) = f (Y₁ i))
    (v : ∀ i ≤ n+1, dist (Y₁ i) x ≤ r) :
    L^n*dist (Y₁ 1) (Y₁ 0) ≤ 2*r := by
  have U (i) (k : i ≤ n+1) : Y₁ i ∈ ball x (2*r) :=
    mem_ball.mpr (by linarith only [p,v i k])
  have V (i : ℕ) (a : i ≤ n) : L^i*dist (Y₁ 1) (Y₁ 0) ≤ dist (Y₁ (i+1)) (Y₁ i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply le_trans _ (show L*dist (Y₁ (i+1)) (Y₁ i) ≤ dist (Y₁ (i+1+1)) (Y₁ (i+1)) by
        have G := h.growth _ (U (i+1) (by omega)) _ (U i (by omega))
        rwa [← s,← s] at G)
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (zero_lt_one.trans h.factor).le
  exact (V n le_rfl).trans ((dist_triangle_right _ _ x).trans (by
    linarith only [v _ (le_refl (n+1)),v n n.le_succ]))

public lemma earlier_inside (p : 0 < r) (h : Stretch f x (2*r) L M)
    (q : r + dist (f x) x < L*r) (u : dist z x ≤ r) (v : dist (f z) x ≤ r) :
    dist z x < r := by
  have A := h.growth _ (mem_ball.mpr (show dist z x < 2*r by linarith only [p,u]))
    _ (mem_ball_self h.radius)
  apply lt_of_mul_lt_mul_left _ (zero_lt_one.trans h.factor).le
  linarith only [A,dist_triangle_right (f z) (f x) x,v,q]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
