module

public import MandelbrotArea.ImaginaryPreimages
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Alternating inverse trajectories

The path starts near the second critical value. All the guards preceding
the landing are in a common annulus. Their dependence on the parameter
is small enough to solve the matching problem by contraction.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

variable {W : Window} {A : Axis} {s w x y : ℂ} {j : ℕ}

@[expose] public def Path (W : Window) (A : Axis) (s : ℂ) : ℕ → ℂ → Prop
  | 0, z => West A z ∧ W.F s z = 0
  | j+1, z => ‖z-A.b‖ ≤ 11/100 ∧ South A (W.F s z) ∧ Path W A s j (W.F s (W.F s z))

public lemma Path.west (p : Path W A s j x) : West A x := by
  cases j with
  | zero => exact p.1
  | succ j => unfold West; linarith [p.1]

public lemma Path.hit (p : Path W A s j x) : (W.F s)^[2*j+1] x = 0 := by
  induction j generalizing x with
  | zero => exact p.2
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega,iterate_succ_apply,iterate_succ_apply]
    exact ih p.2.2

variable (g : W.Good)
include g

public lemma path_exists (j : ℕ) (hs : Near A s) : ∃ z, Path W A s j z := by
  induction j with
  | zero => exact last g hs
  | succ j ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨v,hv,e⟩ := pull_a g hs hy.west
    obtain ⟨z,hz,f⟩ := pull_b g hs hv
    exact ⟨z,hz,f.symm ▸ hv,by rw [f,e]; exact hy⟩

public lemma path_gap (hs : Near A s) (p : Path W A s j x) :
    759/1000 ≤ ‖x-A.t‖ := by
  cases j with
  | zero =>
    linarith [norm_bridge A.model x A.t,norm_sub_rev A.model x,
      last_close g hs p.1 p.2,A.model_gap]
  | succ j =>
    have h := norm_bridge A.b x A.t
    rw [norm_sub_rev A.b x,show A.b-A.t=-1 by rw [Axis.b]; ring] at h
    norm_num at h
    linarith [p.1]

public lemma guards (hs : Near A s) (p : Path W A s j x) (i : ℕ) (hi : i < 2*j+1) :
    86/100 ≤ ‖(W.F s)^[i] x‖ ∧ ‖(W.F s)^[i] x‖ ≤ 185/100 := by
  induction j generalizing i x with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [iterate_zero_apply]
    exact ⟨by linarith [p.west.norm.1],p.west.norm.2⟩
  | succ j ih =>
    match i with
    | 0 => exact ⟨by rw [iterate_zero_apply]; linarith [p.west.norm.1],p.west.norm.2⟩
    | 1 => exact ⟨south_guard g hs p.2.1 (path_gap g hs p.2.2),
        by rw [iterate_one]; linarith [South.norm p.2.1]⟩
    | i+2 => rw [iterate_succ_apply,iterate_succ_apply]; exact ih p.2.2 i (by omega)

public lemma path_dist (hs : Near A s) (hw : Near A w)
    (p : Path W A s j x) (u : Path W A w j y) : ‖x-y‖ ≤ ‖s-w‖ := by
  have ns : ‖s‖ ≤ 3 := by linarith [hs.norm]
  have nw : ‖w‖ ≤ 3 := by linarith [hw.norm]
  induction j generalizing x y with
  | zero =>
    have a := g.F_lower ns nw (by linarith [p.west.norm.2] : ‖x‖ ≤ 3)
      (by linarith [u.west.norm.2] : ‖y‖ ≤ 3)
    rw [p.2,u.2,sub_self,norm_zero] at a
    have l : 196/100 ≤ ‖x+y‖ := by
      linarith [sum_lower A.b x y,A.b_bounds.1,show ‖x-A.b‖ ≤ 43/100 from p.1,
        show ‖y-A.b‖ ≤ 43/100 from u.1]
    nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (x-y)),norm_nonneg (x-y)]
  | succ j ih =>
    have t := ih p.2.2 u.2.2
    have a := g.F_lower ns nw (by linarith [South.norm p.2.1] : ‖W.F s x‖ ≤ 3)
      (by linarith [South.norm u.2.1] : ‖W.F w y‖ ≤ 3)
    have l : 148/100 ≤ ‖W.F s x+W.F w y‖ := by
      linarith [sum_lower A.a (W.F s x) (W.F w y),A.a_unit,
        show ‖W.F s x-A.a‖ ≤ 26/100 from p.2.1,show ‖W.F w y-A.a‖ ≤ 26/100 from u.2.1]
    have b : ‖W.F s x-W.F w y‖ ≤ 14/10*‖s-w‖ := by
      nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (W.F s x-W.F w y)),
        norm_nonneg (s-w)]
    have e := g.F_lower ns nw (by linarith [p.west.norm.2] : ‖x‖ ≤ 3)
      (by linarith [u.west.norm.2] : ‖y‖ ≤ 3)
    have m : 26/10 ≤ ‖x+y‖ := by
      linarith [sum_lower A.b x y,A.b_bounds.1,p.1,u.1]
    nlinarith [mul_le_mul_of_nonneg_right m (norm_nonneg (x-y)),norm_nonneg (x-y)]

public lemma path_anchor (p : Path W A A.t j x) :
    ‖x-A.b‖ ≤ 1/1000+43/100*(1/4:ℝ)^j := by
  have b {z d : ℂ} (hz : ‖z‖ ≤ 4) :
      (2*‖d‖-‖z-d‖)*‖z-d‖ ≤ ‖W.F A.t z-(A.t+d^2)‖+1/1000 := by
    have h := norm_bridge (A.t+z^2) (W.F A.t z) (A.t+d^2)
    rw [add_sub_add_left_eq_sub,show z^2-d^2=(z+d)*(z-d) by ring,norm_mul,
      norm_sub_rev (A.t+z^2) (W.F A.t z)] at h
    have e := sum_lower d z d
    rw [sub_self,norm_zero,sub_zero] at e
    linarith [g.value (by linarith [A.unit] : ‖A.t‖ ≤ 4) hz,
      mul_le_mul_of_nonneg_right e (norm_nonneg (z-d))]
  induction j generalizing x with
  | zero =>
    rw [pow_zero]
    linarith [show ‖x-A.b‖ ≤ 43/100 from p.1]
  | succ j ih =>
    have d := ih p.2.2
    have ha := b (d := A.a) (by linarith [South.norm p.2.1] : ‖W.F A.t x‖ ≤ 4)
    rw [A.a_unit,A.a_image] at ha
    have hb := b (d := A.b) (by linarith [p.west.norm.2] : ‖x‖ ≤ 4)
    rw [A.b_image] at hb
    have u : 174/100*‖W.F A.t x-A.a‖ ≤ ‖W.F A.t (W.F A.t x)-A.b‖+1/1000 := by
      nlinarith [mul_le_mul_of_nonneg_right (show ‖W.F A.t x-A.a‖ ≤ 26/100 from p.2.1)
        (norm_nonneg (W.F A.t x-A.a))]
    have v : 271/100*‖x-A.b‖ ≤ ‖W.F A.t x-A.a‖+1/1000 := by
      nlinarith [mul_le_mul_of_nonneg_right p.1 (norm_nonneg (x-A.b)),
        mul_le_mul_of_nonneg_right A.b_bounds.1 (norm_nonneg (x-A.b))]
    rw [pow_succ]
    linarith [show 0 ≤ (1/4:ℝ)^j by positivity]

end Imaginary

end
end MandelbrotArea.Periods.Renorm
