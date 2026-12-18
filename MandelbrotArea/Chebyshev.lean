module

public import MandelbrotArea.InverseStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Solving the critical equation for arbitrarily long returns

The backwards orbit of zero is taken entirely in the disk about 2. The
second forward image from zero is matched to it by varying the parameter
near -2. This gives a center in every good window for each large period.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window

variable (W : Window)

@[expose] public def start (s : ℂ) := W.F s 0
@[expose] public def second (s : ℂ) := W.F s (W.start s)

/-- An expanding prehistory from the disk about 2. -/
public structure Path (m : ℕ) (s z : ℂ) : Prop where
  hit : (W.F s)^[m] z = 0
  chain : ∀ i, i < m → Right ((W.F s)^[i] z)

public structure Landing (m : ℕ) (s : ℂ) : Prop where
  near : Near s
  path : W.Path m s (W.second s)

namespace Good

variable {W} {s w : ℂ} (g : W.Good)
include g

public lemma start_close (hs : Near s) : ‖W.start s-s‖ ≤ 1/1000 := by
  have h := g.value (by linarith [hs.norm] : ‖s‖ ≤ 4) (by norm_num : ‖(0:ℂ)‖ ≤ 4)
  simpa only [start,zero_pow (by decide : 2 ≠ 0),add_zero] using h

public lemma start_disk (hs : Near s) : ‖W.start s-(-2)‖ ≤ 1/20 :=
  (norm_bridge _ s _).trans (by linarith [g.start_close hs, show ‖s-(-2)‖ ≤ 1/25 from hs])

public lemma start_bound (hs : Near s) : ‖W.start s‖ ≤ 21/10 := by
  linarith [norm_sub_norm_le (W.start s) s,g.start_close hs,hs.norm]

public lemma start_lower (hs : Near s) : 19/10 ≤ ‖W.start s‖ := by
  have t := norm_sub_norm_le (-2:ℂ) (W.start s)
  rw [norm_sub_rev,norm_neg,show ‖(2:ℂ)‖ = 2 by norm_num] at t
  linarith [g.start_disk hs]

public lemma second_diff (hs : Near s) (hw : Near w) :
    ‖W.second s-W.second w+3*(s-w)‖ ≤ 1/4*‖s-w‖ := by
  let x := W.start s
  let y := W.start w
  have a : ‖(x-y)-(s-w)‖ ≤ ‖s-w‖/500 := by
    have t := g.lipschitz (by linarith [hs.norm] : ‖s‖ ≤ 3) (by linarith [hw.norm] : ‖w‖ ≤ 3)
      (by norm_num : ‖(0:ℂ)‖ ≤ 12) (by norm_num : ‖(0:ℂ)‖ ≤ 12)
    rw [show (x-y)-(s-w)=(x-s)-(y-w) by ring]
    simpa only [err,sub_self,norm_zero,add_zero,x,y,start,F,zero_pow (by decide : 2 ≠ 0)] using t
  have d : ‖x-y‖ ≤ 11/10*‖s-w‖ := by linarith [norm_sub_norm_le (x-y) (s-w),norm_nonneg (s-w)]
  have b : ‖x+y+4‖ ≤ 1/10 := by
    rw [show x+y+4=(x-(-2))+(y-(-2)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (g.start_disk hs) (g.start_disk hw) |>.trans_eq
      (by norm_num))
  have nx : ‖x‖ ≤ 21/10 := g.start_bound hs
  have ny : ‖y‖ ≤ 21/10 := g.start_bound hw
  have e := g.err_diff (by linarith [hs.norm] : ‖s‖ ≤ 3) (by linarith [hw.norm] : ‖w‖ ≤ 3)
    (by linarith : ‖x‖ ≤ 3) (by linarith : ‖y‖ ≤ 3)
  change ‖W.F s x-W.F w y+3*(s-w)‖ ≤ _
  rw [diff,show s-w+(x+y)*(x-y)+(W.err (s,x^2)-W.err (w,y^2))+3*(s-w) =
    (x+y+4)*(x-y)-4*((x-y)-(s-w))+(W.err (s,x^2)-W.err (w,y^2)) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) e).trans ?_)
  rw [norm_mul,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  have t : ‖x+y‖ ≤ 5 := by linarith [norm_add_le x y]
  nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg (x-y)),
    mul_le_mul_of_nonneg_right t (norm_nonneg (x-y)),norm_nonneg (s-w)]

public lemma second_anchor : ‖W.second (-2)-2‖ ≤ 1/100 := by
  have p : Near (-2) := by norm_num [Near]
  let x := W.start (-2)
  have n : ‖x‖ ≤ 21/10 := g.start_bound p
  have h : ‖x-(-2)‖ ≤ 1/1000 := g.start_close p
  change ‖W.F (-2) x-2‖ ≤ _
  apply (norm_bridge _ ((-2)+x^2) _).trans
  have y := g.value (by norm_num : ‖(-2:ℂ)‖ ≤ 4) (by linarith : ‖x‖ ≤ 4)
  rw [show -2+x^2-2=(x-(-2))*(x-2) by ring,norm_mul]
  have v := norm_sub_le x 2
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at v
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (x-2))]

public lemma path_exists (m : ℕ) (hs : Near s) : ∃ z, W.Path m s z := by
  induction m with
  | zero => exact ⟨0,rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih
    have sm : ‖y-2‖ ≤ 2 := by
      rcases m.eq_zero_or_pos with rfl|p
      · have h : y = 0 := hy.hit
        rw [h]; norm_num
      · have h : Right y := hy.chain 0 p
        unfold Right at h
        linarith
    obtain ⟨z,hz,e⟩ := g.lift hs sm
    refine ⟨z,by rw [iterate_succ_apply,e,hy.hit],?_⟩
    intro i hi
    cases i with
    | zero => exact hz
    | succ i => rw [iterate_succ_apply,e]; exact hy.chain i (by omega)

public lemma path_dist {m : ℕ} {z y : ℂ} (hs : Near s) (hw : Near w)
    (p : W.Path m s z) (t : W.Path m w y) : ‖z-y‖ ≤ ‖s-w‖ := by
  induction m generalizing z y with
  | zero => rw [show z=0 from p.hit,show y=0 from t.hit,sub_self,norm_zero]; positivity
  | succ m ih =>
    have d := ih (z := W.F s z) (y := W.F w y)
      ⟨by rw [← iterate_succ_apply]; exact p.hit,
        fun i hi ↦ by rw [← iterate_succ_apply]; exact p.chain _ (by omega)⟩
      ⟨by rw [← iterate_succ_apply]; exact t.hit,
        fun i hi ↦ by rw [← iterate_succ_apply]; exact t.chain _ (by omega)⟩
    linarith [g.expand hs hw (show Right z from p.chain 0 (by omega))
      (show Right y from t.chain 0 (by omega)),norm_nonneg (s-w)]

public lemma path_anchor {m : ℕ} {z : ℂ} (p : W.Path m (-2) z) :
    ‖z-2‖ ≤ 1/1000+2*(1/2:ℝ)^m := by
  induction m generalizing z with
  | zero => rw [show z=0 from p.hit]; norm_num
  | succ m ih =>
    have d := ih (z := W.F (-2) z)
      ⟨by rw [← iterate_succ_apply]; exact p.hit,
        fun i hi ↦ by rw [← iterate_succ_apply]; exact p.chain _ (by omega)⟩
    have e := g.value (by norm_num : ‖(-2:ℂ)‖ ≤ 4) (by norm_num : ‖(2:ℂ)‖ ≤ 4)
    rw [show (-2:ℂ)+2^2=2 by norm_num] at e
    have a : Near (-2) := by norm_num [Near]
    have b := g.expand a a (show Right z from p.chain 0 (by omega)) (by norm_num [Right] : Right 2)
    rw [sub_self,norm_zero] at b
    rw [pow_succ]
    linarith [norm_bridge (W.F (-2) z) 2 (W.F (-2) 2),norm_sub_rev (W.F (-2) 2) 2,
      show 0 ≤ (1/2:ℝ)^m by positivity]

public theorem landing_exists {m : ℕ} (hm : 10 ≤ m) : ∃ s, W.Landing m s := by
  have ex (s : ℂ) : ∃ z, Near s → W.Path m s z := by
    by_cases h : Near s
    · obtain ⟨z,hz⟩ := g.path_exists m h
      exact ⟨z,fun _ ↦ hz⟩
    · exact ⟨0,fun a ↦ (h a).elim⟩
  choose z path using ex
  let f (s : ℂ) := s+(W.second s-z s)/3
  have lip (s w : ℂ) (hs : Near s) (hw : Near w) : ‖f s-f w‖ ≤ 1/2*‖s-w‖ := by
    rw [show f s-f w = ((W.second s-W.second w+3*(s-w))-(z s-z w))/3 by unfold f; ring,
      norm_div,show ‖(3:ℂ)‖=3 by norm_num]
    linarith [norm_sub_le (W.second s-W.second w+3*(s-w)) (z s-z w),g.second_diff hs hw,
      g.path_dist hs hw (path s hs) (path w hw),norm_nonneg (s-w)]
  have u : Near (-2) := by norm_num [Near]
  have anchor : ‖f (-2)-(-2)‖ ≤ 1/50 := by
    unfold f
    rw [add_sub_cancel_left,norm_div,show ‖(3:ℂ)‖=3 by norm_num]
    have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm
    linarith [g.path_anchor (path (-2) u),g.second_anchor,norm_sub_rev (z (-2)) 2,
      norm_bridge (W.second (-2)) 2 (z (-2))]
  have maps (s : ℂ) (h : ‖s-(-2)‖ ≤ 1/25) : ‖f s-(-2)‖ ≤ 1/25 :=
    (norm_bridge _ (f (-2)) _).trans (by linarith [lip s (-2) h u])
  obtain ⟨s,hs,e⟩ := contract (by norm_num) maps lip
  have eq : W.second s = z s := by unfold f at e; linear_combination 3*e
  exact ⟨s,hs,eq.symm ▸ path s hs⟩

end Good
end Window

end
end MandelbrotArea.Periods.Renorm
