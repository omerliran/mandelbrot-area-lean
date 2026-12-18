module

public import MandelbrotArea.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The expanding part of a return near the Chebyshev parameter

A single inverse iterate is defined by contraction. Every estimate is
uniform over the original window and allows complex parameter changes.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

@[expose] public def Near (s : ℂ) := ‖s-(-2)‖ ≤ 1/25
@[expose] public def Right (x : ℂ) := ‖x-2‖ ≤ 3/4

public lemma Near.norm {s : ℂ} (h : Near s) : ‖s‖ ≤ 51/25 := by
  have := norm_sub_norm_le s (-2)
  unfold Near at h
  rw [sub_neg_eq_add] at h
  norm_num at this
  linarith

public lemma Right.norm {z : ℂ} (h : Right z) : ‖z‖ ≤ 11/4 := by
  have := norm_sub_norm_le z 2
  unfold Right at h
  norm_num at this
  linarith

public lemma Right.lower {z : ℂ} (h : Right z) : 5/4 ≤ ‖z‖ := by
  have := norm_sub_norm_le (2:ℂ) z
  unfold Right at h
  rw [norm_sub_rev] at this
  norm_num at this
  linarith

public lemma norm_bridge (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

namespace Window

variable (W : Window) {s w z y : ℂ}

public lemma split (s z : ℂ) : W.F s z = s+z^2+W.err (s,z^2) := by
  simp [F,err]

public lemma diff (s z w y : ℂ) :
    W.F s z-W.F w y = s-w+(z+y)*(z-y)+(W.err (s,z^2)-W.err (w,y^2)) := by
  rw [split,split]
  ring

namespace Good

variable {W} (g : W.Good)
include g

public lemma err_diff (hs : ‖s‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hz : ‖z‖ ≤ 3) (hy : ‖y‖ ≤ 3) :
    ‖W.err (s,z^2)-W.err (w,y^2)‖ ≤ (‖s-w‖+‖z+y‖*‖z-y‖)/500 := by
  rw [← norm_mul,show (z+y)*(z-y)=z^2-y^2 by ring]
  exact g.lipschitz hs hw (by rw [norm_pow]; nlinarith [norm_nonneg z])
    (by rw [norm_pow]; nlinarith [norm_nonneg y])

public lemma F_upper (hs : ‖s‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hz : ‖z‖ ≤ 3) (hy : ‖y‖ ≤ 3) :
    ‖W.F s z-W.F w y‖ ≤ 501/500*(‖s-w‖+‖z+y‖*‖z-y‖) := by
  rw [diff]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (g.err_diff hs hw hz hy)).trans ?_)
  rw [norm_mul]
  linarith

public lemma F_lower (hs : ‖s‖ ≤ 3) (hw : ‖w‖ ≤ 3) (hz : ‖z‖ ≤ 3) (hy : ‖y‖ ≤ 3) :
    499/500*‖z+y‖*‖z-y‖ ≤ ‖W.F s z-W.F w y‖+501/500*‖s-w‖ := by
  have h : ‖(z+y)*(z-y)‖ ≤ ‖W.F s z-W.F w y‖ + ‖s-w‖ +
      ‖W.err (s,z^2)-W.err (w,y^2)‖ := by
    rw [diff]
    have e := norm_sub_le (s-w+(z+y)*(z-y)+(W.err (s,z^2)-W.err (w,y^2)))
      (s-w)
    rw [show s-w+(z+y)*(z-y)+(W.err (s,z^2)-W.err (w,y^2))-(s-w)
      = (z+y)*(z-y)+(W.err (s,z^2)-W.err (w,y^2)) by ring] at e
    have t := norm_sub_le ((z+y)*(z-y)+(W.err (s,z^2)-W.err (w,y^2)))
      (W.err (s,z^2)-W.err (w,y^2))
    rw [add_sub_cancel_right] at t
    exact t.trans (add_le_add_left e _)
  rw [norm_mul] at h
  linarith [g.err_diff hs hw hz hy]

public lemma expand (hs : Near s) (hw : Near w) (hz : Right z) (hy : Right y) :
    12/5*‖z-y‖ ≤ ‖W.F s z-W.F w y‖+11/10*‖s-w‖ := by
  have l : 5/2 ≤ ‖z+y‖ := by
    have h := norm_sub_norm_le (4:ℂ) (z+y)
    rw [norm_sub_rev,show (z+y)-(4:ℂ)=(z-2)+(y-2) by ring] at h
    norm_num at h
    linarith [norm_add_le (z-2) (y-2),show ‖z-2‖ ≤ 3/4 from hz,show ‖y-2‖ ≤ 3/4 from hy]
  have a := g.F_lower (by linarith [hs.norm] : ‖s‖ ≤ 3) (by linarith [hw.norm] : ‖w‖ ≤ 3)
      (by linarith [hz.norm] : ‖z‖ ≤ 3) (by linarith [hy.norm] : ‖y‖ ≤ 3)
  nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (z-y)),
    norm_nonneg (s-w),norm_nonneg (z-y)]

public lemma lift (hs : Near s) (hy : ‖y-2‖ ≤ 2) :
    ∃ z, Right z ∧ W.F s z = y := by
  let f (z : ℂ) := z-(W.F s z-y)/4
  have b : ‖s‖ ≤ 3 := by linarith [hs.norm]
  have maps (z : ℂ) (hz : ‖z-2‖ ≤ 3/4) : ‖f z-2‖ ≤ 3/4 := by
    have n := Right.norm hz
    have e : f z-2 = ((y-2)-(s-(-2))-(z-2)^2-W.err (s,z^2))/4 := by
      unfold f; rw [split]; ring
    rw [e,norm_div]
    rw [show ‖(4:ℂ)‖ = 4 by norm_num]
    have h := g.approx s (z^2) (by linarith) (by rw [norm_pow]; nlinarith [norm_nonneg z])
    have k := norm_sub_le ((y-2)-(s-(-2))) ((z-2)^2)
    rw [norm_pow] at k
    have t : ‖s-(-2)‖ ≤ 1/25 := hs
    nlinarith [norm_nonneg (z-2),norm_sub_le (y-2) (s-(-2)),
      norm_sub_le ((y-2)-(s-(-2))-(z-2)^2) (W.err (s,z^2))]
  have lip (z x : ℂ) (hz : ‖z-2‖ ≤ 3/4) (hx : ‖x-2‖ ≤ 3/4) :
      ‖f z-f x‖ ≤ 1/2*‖z-x‖ := by
    have e : f z-f x = -(((z-2)+(x-2))*(z-x)+(W.err (s,z^2)-W.err (s,x^2)))/4 := by
      dsimp [f]; rw [W.split s z,W.split s x]; ring
    rw [e,norm_div,norm_neg]
    norm_num
    have err := g.err_diff b b (by linarith [Right.norm hz] : ‖z‖ ≤ 3)
      (by linarith [Right.norm hx] : ‖x‖ ≤ 3)
    rw [sub_self,norm_zero] at err
    have h := norm_add_le (((z-2)+(x-2))*(z-x)) (W.err (s,z^2)-W.err (s,x^2))
    rw [norm_mul] at h
    have u : ‖z+x‖ ≤ 6 := by linarith [norm_add_le z x,Right.norm hz,Right.norm hx]
    have v : ‖(z-2)+(x-2)‖ ≤ 3/2 := by linarith [norm_add_le (z-2) (x-2)]
    nlinarith [mul_le_mul_of_nonneg_right u (norm_nonneg (z-x)),
      mul_le_mul_of_nonneg_right v (norm_nonneg (z-x)),norm_nonneg (z-x)]
  obtain ⟨z,hz,h⟩ := contract (by norm_num) maps lip
  exact ⟨z,hz,by unfold f at h; linear_combination -4*h⟩

end Good
end Window

end
end MandelbrotArea.Periods.Renorm
