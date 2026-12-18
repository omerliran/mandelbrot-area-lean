module

public import MandelbrotArea.Locate
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An itinerary test using only a critical orbit

Normalize a q-step critical return by the product of the noncritical
derivatives. These quantities require no parameter derivatives, orbit
continuation, information at other parameters, or component geometry.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

@[expose] public def mark (c : ℂ) (q i : ℕ) :=
  dyn c (q-1) * (quad c)^[q*i] 0

public structure Block (c : ℂ) (q m : ℕ) : Prop where
  entry : ‖mark c q 1-(-2)‖ ≤ 1/50
  follow : ∀ i : ℕ, i < m → ‖mark c q (i+2)-2‖ ≤ 7/10

public lemma Block.next {c : ℂ} {q m : ℕ} (b : Block c q m) : ‖mark c q 1‖ ≤ 5/2 := by
  have h := norm_sub_norm_le (mark c q 1) (-2)
  rw [norm_neg,show ‖(2:ℂ)‖=2 by norm_num] at h
  linarith [b.entry]

namespace Window

variable (W : Window) (s u : ℂ)

public lemma spine_orbit (i : ℕ) :
    W.r*W.spine s u i = (quad (W.param s))^[W.q*(i+1)-1] (W.r^2*u+W.param s) := by
  rw [spine,← orbit_blocks,flat,mul_div_cancel₀ _ W.rp,← iterate_add_apply,Nat.mul_succ]
  congr 2
  have := W.qp
  omega

public lemma V_original (i : ℕ) :
    W.V s i = W.r*dyn (W.param s) (W.q*(i+1)-1) := by
  have a : HasDerivAt (fun u ↦ W.spine s u i) (W.V s i) 0 := by
    simpa only [V,mul_zero,add_zero,mul_one] using W.dir s i 0 1
  have d : HasDerivAt (fun u : ℂ ↦ W.r^2*u+W.param s) (W.r^2) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (W.r^2)).add_const (W.param s)
  have h := (state (W.param s) (W.param s) (W.q*(i+1)-1)).2.comp_of_eq 0 d (by simp)
  have f := a.const_mul W.r
  simp_rw [W.spine_orbit] at f
  have t := f.unique h
  apply mul_left_cancel₀ W.rp
  rw [t,dyn]
  ring

public lemma mark_eq (i : ℕ) : mark (W.param s) W.q (i+1) =
    W.alpha s 0*W.spine s 0 i := by
  have v := W.V_original s 0
  rw [Nat.zero_add,mul_one] at v
  change W.alpha s 0 = _ at v
  have t := W.orbit_blocks s 0 (i+1)
  rw [mul_zero] at t
  rw [mark,t,v,← spine_sq,zero_pow (by decide : 2 ≠ 0)]
  ring

public lemma next_mark (m : ℕ) : mark (W.param s) (W.q*(m+2)) 1 =
    W.V s (m+1)*W.spine s 0 (m+1) := by
  rw [mark,mul_one,V_original]
  have e := W.orbit_blocks s 0 (m+2)
  rw [mul_zero] at e
  rw [e,← spine_sq,zero_pow (by decide : 2 ≠ 0)]
  ring

variable {W s}

public lemma Good.alpha_close (g : W.Good) (hs : ‖s‖ ≤ 3) : ‖W.alpha s 0 - 1‖ ≤ 1/500 := by
  have maps : MapsTo (fun z : ℂ ↦ W.err (s,z)) (ball 0 1)
      (closedBall (W.err (s,0)) (1/500)) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le (W.err (s,z)) (W.err (s,0))).trans (by
      linarith [g.approx s z (by linarith) (by linarith),g.approx s 0 (by linarith) (by simp)])
  have t := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z _ ↦ ((W.err_entire _).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt)
    maps zero_lt_one
  have d := (W.flat_entire (s,0)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℂ) s).prodMk (hasDerivAt_id' (0:ℂ))) rfl
  have e : HasDerivAt (fun z ↦ W.err (s,z)) (W.alpha s 0 - 1) 0 :=
    d.fun_sub ((hasDerivAt_id' (0:ℂ)).const_add s)
  change ‖deriv (fun x : ℂ ↦ W.err (s,x)) 0‖ ≤ _ at t
  rw [e.deriv] at t
  simpa only [div_one] using t

public lemma Good.actual_close (g : W.Good) (hs : ‖s‖ ≤ 3) {i : ℕ}
    (small : ‖mark (W.param s) W.q (i+1)‖ ≤ 3) :
    ‖W.spine s 0 i-mark (W.param s) W.q (i+1)‖ ≤ 1/100 := by
  rw [mark_eq,norm_mul] at small
  rw [mark_eq,← one_sub_mul,norm_mul,norm_sub_rev]
  have l := (g.partial_bounds hs (by simp : ‖(0:ℂ)‖ ≤ 12)).2.1
  have b : ‖W.spine s 0 i‖ ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (W.spine s 0 i))]
  exact (mul_le_mul (g.alpha_close hs) b (norm_nonneg _) (by norm_num)).trans (by norm_num)

public lemma Good.visit (g : W.Good) (hs : ‖s‖ ≤ 3) {m : ℕ}
    (b : Block (W.param s) W.q m) : W.Visit m s := by
  constructor
  · have t : ‖W.spine s 0 0 - s‖ ≤ 1/1000 := by
      simpa only [spine_zero,err,add_zero] using
        g.approx s 0 (by linarith) (by norm_num)
    have d := g.actual_close hs (i := 0) (b.next.trans (by norm_num))
    rw [norm_sub_rev] at t
    unfold Near
    linarith [norm_bridge s (W.spine s 0 0) (mark (W.param s) W.q 1),
      norm_bridge s (mark (W.param s) W.q 1) (-2),b.entry]
  · intro i hi
    have l := b.follow i hi
    have v := norm_sub_norm_le (mark (W.param s) W.q (i+2)) 2
    rw [show ‖(2:ℂ)‖=2 by norm_num] at v
    have t := g.actual_close hs (i := i+1) (by linarith)
    exact (norm_bridge _ (mark (W.param s) W.q (i+2)) _).trans (by linarith)

end Window

public theorem Step.find_child {W : Window} (A : Step W) {c : ℂ} (hc : c ∈ W.box)
    (p : Block c W.q A.m) (n : ‖mark c A.child.q 1‖ ≤ 5/2) : c ∈ A.child.box := by
  obtain ⟨w,hw,rfl⟩ := hc
  apply A.locate (A.good.visit (mem_closedBall_zero_iff.mp hw) p)
  change ‖mark (W.param w) (W.q*(A.m+2)) 1‖ ≤ _ at n
  rwa [W.next_mark,norm_mul] at n

end
end MandelbrotArea.Periods.Renorm
