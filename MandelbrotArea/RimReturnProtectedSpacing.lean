module

public import MandelbrotArea.RimReturnProtected
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform spacing and comparison for all earlier complex preimages
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

open MandelbrotArea.Univalent
variable {R : ℝ} {g : ℂ → ℂ} {y : ℂ}

namespace Protected
variable (v : Protected t q z R g)
include v

public theorem scale : |Q t q| ≤ 20/23*R := by
  have a : |Q t q| ≤ size t q z := le_max_left _ _
  linarith only [v.margin,a]

public theorem normalized :
    Sheet (fun u : ℂ ↦ g (R*u)) := by
  have a (x : ℂ) (l : x ∈ ball 0 1) : (R:ℂ)*x ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg v.chart.pos.le]
    exact mul_lt_of_lt_one_right v.chart.pos (mem_ball_zero_iff.mp l)
  refine ⟨fun x l ↦ (v.chart.ana _ (a x l)).comp_of_eq
    (show AnalyticAt ℂ (fun w : ℂ ↦ R*w) x from analyticAt_const.mul analyticAt_id) rfl,?_⟩
  intro x l y p b
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr v.chart.pos.ne')
    (v.chart.inj (a x l) (a y p) b)

public theorem avoids (l : i ≤ q-1) (b : (quad (t:ℂ))^[i] y = 0) (d : y ≠ z) :
    y ∉ (fun u : ℂ ↦ g (R*u)) '' ball 0 1 := by
  rintro ⟨x,a,rfl⟩
  have k : (R:ℂ)*x ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg v.chart.pos.le]
    exact mul_lt_of_lt_one_right v.chart.pos (mem_ball_zero_iff.mp a)
  rcases l.eq_or_lt with e|e
  · subst i
    apply d
    exact (congrArg g ((v.chart.inv _ k).symm.trans b)).trans v.origin
  exact v.chart.disjoint k e b

public theorem compare (l : i ≤ q-1) (b : (quad (t:ℂ))^[i] y = 0) (d : y ≠ z) :
    dist (t:ℂ) y ≤ 206*dist z y ∧ dist z y ≤ 206*dist (t:ℂ) y := by
  let u := (Q t q:ℂ)/(R:ℂ)
  have a : ‖u‖ ≤ 20/23 := by
    unfold u
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_of_nonneg v.chart.pos.le,div_le_iff₀ v.chart.pos]
    exact v.scale
  have p : ‖u‖ < 1 := a.trans_lt (by norm_num)
  have k := (stretch_mono (norm_nonneg _) a (by norm_num)).trans
    (show stretch (20/23) ≤ 206 by norm_num [stretch])
  have e := v.normalized.outside (v.avoids l b d) p
  have f := v.normalized.opposite (v.avoids l b d) p
  have m : (R:ℂ)*u = (Q t q:ℂ) := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr v.chart.pos.ne')
  simp only [mul_zero,v.origin,m,v.critical] at e f
  exact ⟨e.trans (mul_le_mul_of_nonneg_right k dist_nonneg),
    f.trans (mul_le_mul_of_nonneg_right k dist_nonneg)⟩

public theorem spacing (p : 0 < q) :
    Spacing t (q-1) z (1/(16*D q (q-1) t^2)) := by
  rw [← v.origin]
  apply v.chart.spacing
  rw [v.origin]
  change 4*(1/(16*D q (q-1) t^2))*realWeight t z q ≤ R
  rw [← sq_abs (D q (q-1) t),D_abs v.shadow p]
  have f : 0 < realWeight t z q := by
    rw [← D_abs v.shadow p]
    exact abs_pos.mpr (D_ne v.shadow (by omega))
  field_simp
  linarith only [v.product]

end Protected

end Inverse

end
end MandelbrotArea.Rigidity.Segment
