module

public import MandelbrotArea.SlitGap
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two omitted points off a single ray

This quantitative form is convenient for three distant corners
of a square.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma angular_gap (l : 7/8 ≤ ‖x‖) (u : ‖x‖ ≤ 13/8)
    (v : 7/8 ≤ ‖y‖) (w : ‖y‖ ≤ 13/8) (m : 15/16 ≤ ‖x-y‖) :
    1/100 ≤ x.re + ‖x‖ ∨ 1/100 ≤ y.re + ‖y‖ := by
  have e : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
    ring
  have d : (‖x‖-‖y‖)^2 ≤ (3/4:ℝ)^2 := by
    nlinarith [show -(3/4:ℝ) ≤ ‖x‖-‖y‖ by linarith,show ‖x‖-‖y‖ ≤ 3/4 by linarith]
  by_contra! h
  have z := (neg_le_abs (x+y).re).trans (Complex.abs_re_le_norm _)
  rw [Complex.add_re] at z
  have b : ‖x‖+‖y‖-1/50 ≤ ‖x+y‖ :=
    by linarith [h.1,h.2]
  have a := pow_le_pow_left₀ (by linarith) b 2
  linarith [pow_le_pow_left₀ (by norm_num) m 2]

public lemma divide_mark (b : ‖z-p‖ = R) (q : ℂ) :
    ‖(q-p)/(z-p)‖ = dist q p / R := by rw [norm_div,b,dist_eq_norm]

public lemma corner_angle (h : 0 < R) (b : dist z p = R)
    (u : dist x p ∈ Icc (7*R/8) (13*R/8))
    (w : dist y p ∈ Icc (7*R/8) (13*R/8))
    (m : 15*R/16 ≤ dist x y) :
    ∃ v, (v = x ∨ v = y) ∧ ‖(v-p)/(z-p)‖ ≤ 2 ∧
      1/100 ≤ ((v-p)/(z-p)).re+‖(v-p)/(z-p)‖ := by
  rw [dist_eq_norm] at b
  have a (v : ℂ) (d : dist v p ∈ Icc (7*R/8) (13*R/8)) :
      7/8 ≤ ‖(v-p)/(z-p)‖ ∧ ‖(v-p)/(z-p)‖ ≤ 13/8 := by
    rw [divide_mark b,le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith [d.1,d.2]
  have d : 15/16 ≤ ‖(x-p)/(z-p) - (y-p)/(z-p)‖ := by
    rw [← sub_div,sub_sub_sub_cancel_right,norm_div,b,le_div_iff₀ h,← dist_eq_norm]
    linarith
  obtain ⟨l,j⟩ := a _ u
  obtain ⟨k,t⟩ := a _ w
  rcases angular_gap l j k t d with e|e
  · exact ⟨_,Or.inl rfl,by linarith,e⟩
  exact ⟨_,Or.inr rfl,by linarith,e⟩

end
end MandelbrotArea.Univalent
