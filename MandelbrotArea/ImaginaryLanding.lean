module

public import MandelbrotArea.ImaginaryPath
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
# Matching the two halves of an imaginary return

One scaled Newton step, with the derivative frozen at the model, is a
contraction on the parameter disk. This constructs the required center.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

public structure Landing (W : Window) (A : Axis) (j : ℕ) (s : ℂ) : Prop where
  near : Near A s
  path : Path W A s j (W.second s)

variable {W : Window} {A : Axis} {s w : ℂ} {j : ℕ} (g : W.Good)
include g

public lemma start_close (hs : Near A s) : ‖W.start s-s‖ ≤ 1/1000 := by
  have h := g.value (by linarith [hs.norm] : ‖s‖ ≤ 4) (by norm_num : ‖(0:ℂ)‖ ≤ 4)
  simpa only [Window.start,zero_pow (by decide : 2 ≠ 0),add_zero] using h

public lemma start_near (hs : Near A s) : ‖W.start s-A.t‖ ≤ 11/1000 :=
  (norm_bridge _ s _).trans (by linarith [start_close g hs,show ‖s-A.t‖ ≤ 1/100 from hs])

public lemma start_norm (hs : Near A s) : 98/100 ≤ ‖W.start s‖ ∧ ‖W.start s‖ ≤ 102/100 := by
  have h := norm_sub_norm_le A.t (W.start s)
  rw [norm_sub_rev] at h
  constructor <;> linarith [A.unit,start_near g hs,norm_sub_norm_le (W.start s) A.t]

public lemma second_diff (hs : Near A s) (hw : Near A w) :
    ‖W.second s-W.second w-A.slope*(s-w)‖ ≤ 1/20*‖s-w‖ := by
  let x := W.start s
  let y := W.start w
  have a : ‖(x-y)-(s-w)‖ ≤ ‖s-w‖/500 := by
    have t := g.lipschitz (by linarith [hs.norm] : ‖s‖ ≤ 3) (by linarith [hw.norm] : ‖w‖ ≤ 3)
      (by norm_num : ‖(0:ℂ)‖ ≤ 12) (by norm_num : ‖(0:ℂ)‖ ≤ 12)
    rw [show (x-y)-(s-w)=(x-s)-(y-w) by ring]
    simpa only [Window.err,sub_self,norm_zero,add_zero,x,y,Window.start,Window.F,
      zero_pow (by decide : 2 ≠ 0)] using t
  have d : ‖x-y‖ ≤ 11/10*‖s-w‖ := by linarith [norm_sub_norm_le (x-y) (s-w),norm_nonneg (s-w)]
  have b : ‖x+y-2*A.t‖ ≤ 22/1000 := by
    rw [show x+y-2*A.t=(x-A.t)+(y-A.t) by ring]
    exact (norm_add_le _ _).trans (add_le_add (start_near g hs) (start_near g hw)
      |>.trans_eq (by norm_num))
  have nx : ‖x‖ ≤ 102/100 := (start_norm g hs).2
  have ny : ‖y‖ ≤ 102/100 := (start_norm g hw).2
  have e := g.err_diff (by linarith [hs.norm] : ‖s‖ ≤ 3) (by linarith [hw.norm] : ‖w‖ ≤ 3)
    (by linarith : ‖x‖ ≤ 3) (by linarith : ‖y‖ ≤ 3)
  change ‖W.F s x-W.F w y-A.slope*(s-w)‖ ≤ _
  rw [Window.diff,show s-w+(x+y)*(x-y)+(W.err (s,x^2)-W.err (w,y^2))-A.slope*(s-w) =
    (x+y-2*A.t)*(x-y)+2*A.t*((x-y)-(s-w))+(W.err (s,x^2)-W.err (w,y^2)) by
      rw [Axis.slope]; ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) e).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,A.unit,show ‖(2:ℂ)‖ = 2 by norm_num]
  have t : ‖x+y‖ ≤ 3 := by linarith [norm_add_le x y]
  nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg (x-y)),
    mul_le_mul_of_nonneg_right t (norm_nonneg (x-y)),norm_nonneg (s-w)]

public lemma second_anchor (A : Axis) : ‖W.second A.t-A.b‖ ≤ 4/1000 := by
  let x := W.start A.t
  have n : ‖x‖ ≤ 102/100 := (start_norm g (near_self A)).2
  have h : ‖x-A.t‖ ≤ 1/1000 := start_close g (near_self A)
  change ‖W.F A.t x-A.b‖ ≤ _
  apply (norm_bridge _ (A.t+x^2) _).trans
  have y := g.value (by linarith [A.unit] : ‖A.t‖ ≤ 4) (by linarith : ‖x‖ ≤ 4)
  rw [show A.t+x^2-A.b=(x-A.t)*(x+A.t) by
    rw [Axis.b,show (x-A.t)*(x+A.t)=x^2-A.t^2 by ring,A.sq]; ring,norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (x+A.t)),norm_add_le x A.t,A.unit]

public theorem landing_exists (A : Axis) (hj : 5 ≤ j) : ∃ s, Landing W A j s := by
  have ex (s : ℂ) : ∃ z, Near A s → Path W A s j z := by
    by_cases h : Near A s
    · obtain ⟨z,hz⟩ := path_exists g j h
      exact ⟨z,fun _ ↦ hz⟩
    · exact ⟨0,fun a ↦ (h a).elim⟩
  choose z path using ex
  have n : 0 < ‖A.slope‖ := by linarith [A.slope_bound]
  have nz : A.slope ≠ 0 := norm_pos_iff.mp n
  let f (s : ℂ) := s+(z s-W.second s)/A.slope
  have lip (s w : ℂ) (hs : Near A s) (hw : Near A w) : ‖f s-f w‖ ≤ 1/2*‖s-w‖ := by
    rw [show f s-f w = ((z s-z w)-(W.second s-W.second w-A.slope*(s-w)))/A.slope by
      unfold f; field_simp; ring,norm_div,div_le_iff₀ n]
    linarith [norm_sub_le (z s-z w) (W.second s-W.second w-A.slope*(s-w)),
      second_diff g hs hw,path_dist g hs hw (path s hs) (path w hw),
      mul_le_mul_of_nonneg_right A.slope_bound (norm_nonneg (s-w)),norm_nonneg (s-w)]
  have u := near_self A
  have anchor : ‖f A.t-A.t‖ ≤ 1/200 := by
    unfold f
    rw [add_sub_cancel_left,norm_div,div_le_iff₀ n]
    have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hj
    linarith [path_anchor g (path A.t u),second_anchor g A,norm_sub_rev (W.second A.t) A.b,
      norm_bridge (z A.t) A.b (W.second A.t),A.slope_bound]
  have maps (s : ℂ) (h : ‖s-A.t‖ ≤ 1/100) : ‖f s-A.t‖ ≤ 1/100 :=
    (norm_bridge _ (f A.t) _).trans (by linarith [lip s A.t h u])
  obtain ⟨s,hs,e⟩ := contract (by norm_num) maps lip
  have eq : W.second s = z s := by
    unfold f at e
    have t := (div_eq_zero_iff.mp (add_left_cancel (e.trans (add_zero s).symm))).resolve_right nz
    exact (sub_eq_zero.mp t).symm
  exact ⟨s,hs,eq.symm ▸ path s hs⟩

end Imaginary

end
end MandelbrotArea.Periods.Renorm
