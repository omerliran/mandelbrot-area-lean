module

public import MandelbrotArea.LevelComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# A disk controlled by the derivative at preimages of one
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)

public theorem interior (u : AnalyticOnNhd ℂ h (closedBall a R)) (p : 0 < R)
    (e : exp (h a) = 1) (y : 163840 ≤ B)
    (b : ∀ v ∈ closedBall a R, exp (h v) = 1 → R * ‖deriv h v‖ ≤ 2*B)
    (t : z ∈ ball a (R/(1024*B))) : 2*‖exp (h z)-1‖ < 1 := by
  have o : 0 < B := by linarith
  have g : dist a z*(1024*B) < R := by
    rw [dist_comm]; exact (lt_div_iff₀ (by positivity)).mp (mem_ball.mp t)
  have q := real_zero e
  have k (v) (m : v ∈ level h a (2*(R/4))) : ‖deriv h v‖ ≤ 16*B/R := by
    have l : (R-dist v a)*‖deriv h v‖ ≤ 8*B := by
      apply extend u p q (by linarith)
      · intro w hw ew
        linarith only [b w hw ew,mul_nonneg (dist_nonneg (x:=w) (y:=a)) (norm_nonneg (deriv h w))]
      exact ⟨closedBall_subset_closedBall (by linarith) m.1,m.2⟩
    rw [le_div_iff₀ p]
    linarith only [l,mul_le_mul_of_nonneg_right (mem_closedBall.mp m.1) (norm_nonneg (deriv h v))]
  have i : z ∈ closedBall a (R/4/2) := by
    rw [mem_closedBall,dist_comm]
    linarith only [g,mul_le_mul_of_nonneg_right y (dist_nonneg (x:=a) (y:=z)),
      dist_nonneg (x:=a) (y:=z)]
  have d := increment (u.mono (closedBall_subset_closedBall (by linarith : 2*(R/4) ≤ R)))
    (by positivity) q (by positivity) k i
  have j : ‖h z-h a‖ ≤ 1/8 := by
    refine d.trans ?_
    field_simp
    linarith only [g]
  have s := Complex.norm_exp_sub_one_le (show ‖h z-h a‖ ≤ 1 by linarith only [j])
  rw [Complex.exp_sub,e,div_one] at s
  linarith only [s,j]

end
end MandelbrotArea.LevelLog
