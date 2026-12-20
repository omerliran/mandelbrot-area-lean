module

public import MandelbrotArea.RimReturnPlaneMotionHeight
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
# Derivative bound supplied by a preimage crossing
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

@[expose] public def widthCost (H A : ℝ) :=
  256*(1+A*Span.thickness H)*(A*Punctures.cost (2*H) 1)

/-- A pointwise version of the derivative bound. Its size hypothesis
is imposed at the tested parameter, so it can come from a meeting
with a preimage of arbitrary length. -/
public theorem width_bound (basis : Nearest c R n Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + D ≤ r) (l : i ≤ n) (b : 1 ≤ A)
    (J : ‖critical i a‖^2 ≤ A*dist (Y a) a) :
    ‖dyn a (i+1)‖ ≤ widthCost H A := by
  have C : Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have U : a ∈ ball c r := mem_ball.mpr (by linarith only [h,q])
  have W := ball_subset_closedBall U
  have X : 0 < dist (Y a) a := dist_pos.mpr (sub_ne_zero.mp (basis.nonzero (C.inside W)))
  have T := Span.thickness_pos t
  have K := one_pos.trans_le b
  have L := one_pos.trans_le (cost_one le_rfl (2*H))
  have Q : 1 ≤ 1+A*Span.thickness H := le_add_of_nonneg_right (by positivity)
  refine free_slope (div_pos X L) (one_pos.trans_le Q)
    (fun _ m ↦ basis.absent C W l m) ?_ ?_
  · intro j d
    have o := basis.uniform s q v t e U (d.trans l)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    apply J.trans
    apply (mul_le_mul_of_nonneg_left o K.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ Q (by decide : 2 ≠ 0)))
      (sq_nonneg _)
  field_simp
  exact J

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
