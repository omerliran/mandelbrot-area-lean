module

public import MandelbrotArea.WeightedPeak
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
# Estimating the height at the point of weighted maximum
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

@[expose] public def limitCost (x : ℝ) := 12 * (jetCost x)^3

public lemma limitCost_pos (v : 1 ≤ x) : 0 < limitCost x :=
  mul_pos (by norm_num) (pow_pos (one_pos.trans_le (jetCost_one v)) _)

namespace Triple
variable (a : Triple F G H f g h) (p : Peak f g h z d x)
include a p

public theorem interior (b : w ∈ closedBall (0:ℂ) (1-d/2)) :
    ‖factor F G H w‖ ≤ limitCost x ∧
    ‖Complex.exp (f w) * factor F G H w‖ ≤ limitCost x ∧
    ‖Complex.exp (g w) * factor F G H w‖ ≤ limitCost x ∧
    ‖Complex.exp (h w) * factor F G H w‖ ≤ limitCost x := by
  have m : w ∈ ball (0:ℂ) 2 := closedBall_subset_ball (by linarith only [p.pos]) b
  have t (w) (v : w ∈ closedBall (0:ℂ) (1-d/4)) :
      (f w).re ≤ 16*x^2 ∧ (g w).re ≤ 16*x^2 ∧ (h w).re ≤ 16*x^2 := by
    have y := p.bound w v
    simp only [height,max_le_iff] at y
    exact ⟨y.2.1,y.2.2⟩
  have u := jet a.left.log_ana a.left.base p.pos p.rad p.one p.lower
    (fun w e ↦ (t w e).1) b
  have v := jet a.right.log_ana a.right.base p.pos p.rad p.one p.lower
    (fun w e ↦ (t w e).2.1) b
  have y := jet a.top.log_ana a.top.base p.pos p.rad p.one p.lower
    (fun w e ↦ (t w e).2.2) b
  have j := jetCost_one p.one
  obtain ⟨r,s,l⟩ := a.products m j u v y
  have o : 4 * jetCost x ^ 3 ≤ limitCost x :=
    mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans j) 3)
  rw [← a.left.eq w m,← a.right.eq w m,← a.top.eq w m]
  exact ⟨a.bound m j u v y,r.trans o,s.trans o,l.trans o⟩

public theorem estimate (j : 1 ≤ ‖wr F G 0‖) :
    x ≤ 1+4*Real.log (limitCost x) := by
  have s : closedBall (0:ℂ) (1-d/2) ⊆ ball 0 2 :=
    closedBall_subset_ball (by linarith only [p.pos])
  have t := a.analytic.mono s
  have k : 1 ≤ ‖factor F G H 0‖ := by rwa [a.at_zero]
  have b (u : ℂ → ℂ) (l : AnalyticOnNhd ℂ u (ball 0 2))
      (y : ∀ w ∈ sphere (0:ℂ) (1-d/2), ‖Complex.exp (u w)*factor F G H w‖ ≤ limitCost x) :
      (u z).re ≤ 4*Real.log (limitCost x)/d := by
    have e := common_bound
      (show ‖z‖ < 1-d/2 by linarith only [p.pos,p.norm]) (by linarith only [p.pos])
      (show 0 ≤ d/4 by linarith only [p.pos]) (by linarith only [p.norm]) (l.mono s) t k
      (fun w h ↦ ⟨(a.interior p (sphere_subset_closedBall h)).1,y _ h⟩)
    rw [← Real.le_log_iff_exp_le (limitCost_pos p.one)] at e
    rw [le_div_iff₀ p.pos]
    linarith only [e]
  have m : height f g h z ≤ max 1 (4*Real.log (limitCost x)/d) :=
    max_le_max le_rfl (max_le (b f a.left.log_ana (fun _ v ↦
      (a.interior p (sphere_subset_closedBall v)).2.1))
      (max_le (b g a.right.log_ana (fun _ v ↦ (a.interior p (sphere_subset_closedBall v)).2.2.1))
        (b h a.top.log_ana (fun _ v ↦ (a.interior p (sphere_subset_closedBall v)).2.2.2))))
  rcases le_max_iff.mp m with v|v
  · have o := Real.log_nonneg (show 1 ≤ limitCost x from
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (jetCost_one p.one)))
    linarith only [mul_le_mul_of_nonneg_right v p.pos.le,o,p.value,p.rad]
  rw [le_div_iff₀ p.pos] at v
  linarith only [v,p.value]

end Triple

end
end MandelbrotArea.Cartan
