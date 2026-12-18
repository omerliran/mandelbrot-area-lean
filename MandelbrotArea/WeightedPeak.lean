module

public import MandelbrotArea.WronskianFactor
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
# Choosing a disk on which the logarithmic derivatives are controlled
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

@[expose] public def height (f g h : ℂ → ℂ) (w : ℂ) :=
  max 1 (max (f w).re (max (g w).re (h w).re))

public structure Peak (f g h : ℂ → ℂ) (z : ℂ) (d x : ℝ) : Prop where
  pos : 0 < d
  rad : d ≤ 1
  norm : ‖z‖ = 1-d
  one : 1 ≤ x
  lower : 1 ≤ d*x
  value : x = height f g h z * d
  bound : ∀ w ∈ closedBall (0:ℂ) (1-d/4), height f g h w ≤ 16*x^2

public theorem Triple.peak (a : Triple F G H f g h) :
    ∃ z d x, Peak f g h z d x := by
  have s : closedBall (0:ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  let Q := fun w ↦ height f g h w * (1-‖w‖)^2
  have A : ContinuousOn Q (closedBall (0:ℂ) 1) := by
    have y := Complex.continuous_re.comp_continuousOn (a.left.log_ana.continuousOn.mono s)
    have v := Complex.continuous_re.comp_continuousOn (a.right.log_ana.continuousOn.mono s)
    have k := Complex.continuous_re.comp_continuousOn (a.top.log_ana.continuousOn.mono s)
    exact (continuousOn_const.sup (y.sup (v.sup k))).mul
      ((continuousOn_const.sub continuousOn_id.norm).pow _)
  obtain ⟨z,t,j⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) A
  let d := 1-‖z‖
  let M := height f g h z
  let x := M*d
  have y : 1 ≤ M*d^2 := by
    have e : 1 ≤ Q 0 := by simpa only [Q,norm_zero,sub_zero,one_pow,mul_one] using
      (show 1 ≤ height f g h 0 from le_max_left _ _)
    exact e.trans (j (mem_closedBall_self zero_le_one))
  have p : 0 < d := by
    have k : 0 ≤ d := sub_nonneg.mpr (mem_closedBall_zero_iff.mp t)
    exact k.lt_of_ne (fun e ↦ by rw [← e,zero_pow (by decide : 2 ≠ 0),mul_zero] at y; norm_num at y)
  have l : d ≤ 1 := sub_le_self _ (norm_nonneg _)
  have v : 1 ≤ d*x := by unfold x; linarith only [y]
  have o : 0 < x := pos_of_mul_pos_right (one_pos.trans_le v) p.le
  have b : M ≤ x^2 := by
    have m : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
    unfold x
    linarith only [mul_le_mul_of_nonneg_left y m]
  refine ⟨z,d,x,p,l,by unfold d; ring,v.trans (mul_le_of_le_one_left o.le l),v,rfl,?_⟩
  intro w m
  have r : w ∈ closedBall (0:ℂ) 1 :=
    closedBall_subset_closedBall (by linarith only [p] : 1-d/4 ≤ 1) m
  have e : d/4 ≤ 1-‖w‖ := by linarith only [mem_closedBall_zero_iff.mp m]
  have u : 0 ≤ height f g h w := zero_le_one.trans (le_max_left _ _)
  have f₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) u
  have h₀ : height f g h w * (1-‖w‖)^2 ≤ M*d^2 := j r
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [f₀,h₀,mul_le_mul_of_nonneg_right b (sq_nonneg d)]

end
end MandelbrotArea.Cartan
