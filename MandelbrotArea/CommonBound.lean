module

public import MandelbrotArea.PoissonWeight
import Mathlib.Analysis.Calculus.Deriv.Comp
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


/-!
# Recovering an interior bound from two products with a common factor

The common analytic factor may vanish away from the origin. Only
an upper estimate on the boundary and its value at zero are used.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w a : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

open Complex (exp)

public lemma weight_scale (v : ‖z‖ < r) (u : r ≤ 1) (s : w ∈ sphere (0:ℂ) r)
    (p : 0 ≤ t) (m : 2*t ≤ r-‖z‖) :
    t*((w+z)/(w-z)).re ∈ Icc (0:ℝ) 1 := by
  have l := le_re_herglotzRieszKernel s (mem_ball_zero_iff.mpr v)
  have k := re_herglotzRieszKernel_le s (mem_ball_zero_iff.mpr v)
  simp only [sub_zero] at k l
  have o := (norm_nonneg z).trans_lt v
  constructor
  · exact mul_nonneg p ((div_nonneg (sub_nonneg.mpr v.le) (by positivity)).trans l)
  apply (mul_le_mul_of_nonneg_left k p).trans
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr v)]
  linarith only [m,mul_le_mul_of_nonneg_left (show r+‖z‖ ≤ 2 by linarith) p]

public theorem common_bound (v : ‖z‖ < r) (u : r ≤ 1)
    (p : 0 ≤ t) (m : 2*t ≤ r-‖z‖)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hg : AnalyticOnNhd ℂ g (closedBall 0 r))
    (o : 1 ≤ ‖g 0‖) (b : ∀ w ∈ sphere (0:ℂ) r, ‖g w‖ ≤ B ∧
      ‖exp (f w) * g w‖ ≤ B) :
    Real.exp (t * (f z).re) ≤ B := by
  let H := fun w ↦ exp ((t:ℂ)*weight z r f w) * g w
  have q := (norm_nonneg z).trans_lt v
  have a : AnalyticOnNhd ℂ H (closure (ball 0 r)) := by
    rw [closure_ball _ q.ne']
    exact fun w e ↦ (analyticAt_const.mul (weight_analytic v hf w e)).cexp.mul (hg w e)
  have d : ‖H 0‖ ≤ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      a.differentiableOn.diffContOnCl ?_ (subset_closure (mem_ball_self q))
    intro w s
    rw [frontier_ball _ q.ne'] at s
    have k := weight_scale v u s p m
    obtain ⟨l,y⟩ := b w s
    rw [norm_mul,Complex.norm_exp] at y
    unfold H
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,weight_re v s,← mul_assoc]
    rcases le_total 0 (f w).re with i|i
    · exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_of_le_one_left i k.2)) (norm_nonneg _)).trans y
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos k.1 i))).trans l
  unfold H at d
  rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,weight_zero] at d
  exact (le_mul_of_one_le_right (Real.exp_pos _).le o).trans d

end
end MandelbrotArea.Cartan
