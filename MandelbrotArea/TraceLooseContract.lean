module

public import MandelbrotArea.TraceLooseSlack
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
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Derivative contraction forces spatial separation
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma Slack.absorb (H : Slack ρ δ A R) {d x D : ℝ}
    (u : 0 ≤ d) (l : d ≤ allowance ρ A R j * D) (v : 0 ≤ D) (t : D ≤ ρ^j)
    (b : δ ≤ x) :
    2*x*d + d^2 ≤ allowance ρ A R (j+1) * (2*x*D) := by
  have h := H.clearance
  have X := h.le.trans b
  have W := pow_le_pow_left₀ u (l.trans (mul_le_mul_of_nonneg_right (H.bounds j).2 v)) 2
  have S := mul_le_mul_of_nonneg_left t (sq_nonneg (R*(1+A)))
  have U := S.trans ((H.gap j).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)) (H.gap j).1))
  linarith only [W,mul_le_mul_of_nonneg_right U v,mul_le_mul_of_nonneg_left l X]

/-- Control on a whole disk from derivative bounds at its center. -/
public theorem Slack.distortion (H : Slack ρ δ A R) (b : Clear c z m δ)
    (t : ∀ i ≤ m, ‖mulAt c z i‖ ≤ ρ^i) (p : x ∈ ball z R) :
    dist ((quad c)^[m] x) ((quad c)^[m] z) ≤ allowance ρ A R m * ‖mulAt c z m‖ := by
  induction m with
  | zero => simpa [allowance,mulAt,orbit] using (mem_ball.mp p).le
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',step]
    exact (quadratic ..).trans (H.absorb dist_nonneg
      (ih (fun i l ↦ b i (by omega)) (fun i l ↦ t i (by omega)))
      (norm_nonneg _) (t m (by omega)) (b m (by omega)))

public theorem Slack.separated (H : Slack ρ δ A R) (s : Free c z)
    (b : Clear c z m δ) (q : 0 < m)
    (t : ∀ i ≤ m, ‖mulAt c z i‖ ≤ ρ^i) :
    R-R*(1+A)*ρ ≤ dist ((quad c)^[m] z) z := by
  by_contra! v
  let r := R*(1+A)*ρ + dist ((quad c)^[m] z) z
  apply s.here q (mem_ball_self H.radius) (show r < R by unfold r;linarith)
  intro x p
  have W : ρ^m ≤ ρ := by
    simpa using pow_le_pow_of_le_one H.pos.le H.one.le (show 1 ≤ m from q)
  have D := (H.distortion b t p).trans
    (mul_le_mul (H.bounds m).2 ((t m le_rfl).trans W)
      (norm_nonneg _) ((H.bounds m).1.trans (H.bounds m).2))
  exact mem_closedBall.mpr ((dist_triangle _ ((quad c)^[m] z) _).trans (add_le_add D le_rfl))
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
