module

public import MandelbrotArea.BandCoverage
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
# A certified branch on a whole parameter disk

A centered return with a small safety margin on the annular test yields a
good child. Every point of the child satisfies the test in the original
orbit coordinates. Both upper and lower scale estimates are uniform.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public structure Branch (W : Window) (m : ℕ) (s : ℂ) : Prop where
  good : W.Good
  inside : ‖s‖ ≤ 3
  length : 64 ≤ m
  guard : ∀ i < m, 86/100 ≤ ‖W.Z s i‖ ∧ ‖W.Z s i‖ ≤ 247/100
  hit : W.Z s m = 0

namespace Branch
variable {W : Window} {m i : ℕ} {s w c : ℂ} (b : Branch W m s)
include b

public lemma annulus : Annulus W s m := by
  refine ⟨b.good,b.inside,b.length,fun i hi ↦ ?_⟩
  constructor <;> linarith [(b.guard i hi).1,(b.guard i hi).2]

public lemma band_at (a : ‖w‖ ≤ 3)
    (e : ∀ i < m, ‖W.Z w i-W.Z s i‖ ≤ 1/10000) : Band (W.param w) W.q m := by
  refine ⟨b.length,fun i hi ↦ ?_⟩
  rw [Window.position]
  have v := b.good.V0 a
  have r := norm_sub_norm_le (W.Z s i) (W.Z w i)
  rw [norm_sub_rev] at r
  have l : 859/1000 ≤ ‖W.Z w i‖ := by linarith [(b.guard i hi).1,e i hi]
  have u : ‖W.Z w i‖ ≤ 2471/1000 := by
    linarith [(b.guard i hi).2,e i hi,norm_sub_norm_le (W.Z w i) (W.Z s i)]
  exact ⟨le_trans (by norm_num) (mul_le_mul v.1 l (by norm_num) (norm_nonneg _)),
    (mul_le_mul v.2 u (norm_nonneg _) (by norm_num)).trans (by norm_num)⟩

public lemma check : BlockData.Check (W.param s) W.q m := by
  apply (b.band_at b.inside (by intros; norm_num)).check b.good
    ⟨s,mem_closedBall_zero_iff.mpr b.inside,rfl⟩
  rw [Window.final_mark,b.hit,mul_zero,norm_zero]
  norm_num

@[expose] public def run := b.check.run b.good b.inside

public lemma pass : b.run.Admissible := b.check.pass b.good b.inside

@[expose] public def child := b.run.sub 0

public lemma child_good : b.child.Good := by
  apply b.pass.good_sub (by norm_num : ‖(0:ℂ)‖ ≤ 3)
  rw [Run.localMap,mul_zero,add_zero,mul_zero]
  change W.Z s m / _ = 0
  rw [b.hit,zero_div]

public lemma periods : b.child.q = W.q * (m+1) := rfl

public lemma thin : ‖b.run.τ‖ ≤ 1/1000000 := b.pass.tau_tiny

public lemma params (w : ℂ) : b.child.param w = W.param (s+b.run.τ*w) := by
  rw [child,Run.param_sub,zero_add]
  rfl

public lemma coordinate (p : c ∈ b.child.box) :
    ∃ z, c = W.param z ∧ ‖z‖ ≤ 3 ∧ ‖z-s‖ ≤ 1/100000 ∧ Band c W.q m := by
  obtain ⟨w,u,rfl⟩ := p
  have v := mem_closedBall_zero_iff.mp u
  have a : ‖w‖ ≤ 7 := by linarith
  rw [b.params]
  have z : ‖s+b.run.τ*w‖ ≤ 3 := b.pass.enlarged a
  refine ⟨_,rfl,z,?_,b.band_at z (fun i hi ↦ ?_)⟩
  · rw [add_sub_cancel_left,norm_mul]
    exact (mul_le_mul b.thin v (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · have e := b.pass.displaced a (by norm_num : ‖(0:ℂ)‖ ≤ 16) (show i ≤ b.run.m from hi.le)
    rw [Run.diff,mul_zero] at e
    change ‖W.Z (s+b.run.τ*w) i-W.Z s i‖ ≤ _ at e
    linarith [b.pass.tiny (show i < b.run.m from hi)]

public lemma nested : b.child.box ⊆ W.box := by
  intro c h
  obtain ⟨z,e,t,_⟩ := b.coordinate h
  exact ⟨z,mem_closedBall_zero_iff.mpr t,e.symm⟩

public lemma V_upper (p : i ≤ m) :
    ‖W.V s i‖ ≤ 101/100*(53/10)^i := by
  induction i with
  | zero => simpa using (b.good.V0 b.inside).2
  | succ i ih =>
    rw [Window.V_next,norm_mul,pow_succ]
    exact (mul_le_mul (b.annulus.factor p).2 (ih (Nat.le_of_succ_le p))
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)

public lemma zoom : 1/(3*(53/10:ℝ)^(2*m)) ≤ ‖b.run.τ‖ := by
  change _ ≤ ‖(W.V s m)⁻¹ / W.U s m‖
  rw [norm_div,norm_inv,← one_div,← div_mul_eq_div_div]
  have n := norm_pos_iff.mpr (show W.U s m ≠ 0 from b.run.moves)
  have v := b.annulus.V_pos (le_refl m)
  have u : ‖W.U s m‖ ≤ 13/5 * (101/100*(53/10)^m) := by
    linarith [b.annulus.upper (le_refl m),b.V_upper (le_refl m)]
  apply one_div_le_one_div_of_le (mul_pos v n)
  apply (mul_le_mul (b.V_upper le_rfl) u n.le (by positivity)).trans
  rw [mul_comm 2,pow_mul]
  nlinarith [sq_nonneg ((53/10:ℝ)^m)]

end Branch

end
end MandelbrotArea.Periods.Renorm
