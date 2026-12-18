module

public import MandelbrotArea.ImaginaryLanding
public import MandelbrotArea.BandBranch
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
# Lower bounds on imaginary parameter scales

The two positions of the cycle have different radii. Pairing consecutive
derivative factors avoids using the worse radius twice.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

variable {W : Window} {A : Axis} {s x : ℂ} {i j : ℕ} (g : W.Good)
include g

public lemma path_norm (hs : Near A s) (p : Path W A s j x) :
    ‖x‖ ≤ 153/100 := by
  cases j with
  | zero =>
    have h := approx g hs (by linarith [p.west.norm.2] : ‖x‖ ≤ 4)
    rw [p.2,zero_sub,norm_neg] at h
    have a := norm_sub_le (A.t+x^2) A.t
    rw [add_sub_cancel_left,norm_pow] at a
    nlinarith [A.unit,norm_nonneg x]
  | succ j =>
    linarith [p.1,norm_sub_norm_le x A.b,A.b_bounds.2]

public lemma pair_norm (hs : Near A s) (p : Path W A s j x) (hi : i ≤ j) :
    ‖(W.F s)^[2*i] x‖ ≤ 153/100 ∧
      (i < j → ‖(W.F s)^[2*i+1] x‖ ≤ 126/100) := by
  induction i generalizing j x with
  | zero =>
    rw [mul_zero,iterate_zero_apply,zero_add,iterate_one]
    refine ⟨path_norm g hs p,fun t ↦ ?_⟩
    cases j with
    | zero => omega
    | succ j => exact South.norm p.2.1
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h := ih (x := W.F s (W.F s x)) p.2.2 (by omega)
      rw [show 2*(i+1)+1=2*i+1+1+1 by omega,show 2*(i+1)=2*i+1+1 by omega]
      rw [iterate_succ_apply,iterate_succ_apply,iterate_succ_apply (n := 2*i+1+1),
        iterate_succ_apply (n := 2*i+1)]
      exact ⟨h.1, fun t ↦ h.2 (by omega)⟩

namespace Landing

variable (p : Landing W A j s)
include p

public lemma pair (hi : i ≤ j) :
    ‖W.Z s (2*i)‖ ≤ 126/100 ∧ ‖W.Z s (2*i+1)‖ ≤ 153/100 := by
  have h := pair_norm g p.near p.path hi
  unfold Window.Z
  rw [Window.spine_second]
  refine ⟨?_,h.1⟩
  cases i with
  | zero =>
    rw [mul_zero,Window.spine_start]
    linarith [(start_norm g p.near).2]
  | succ i =>
    rw [show 2*(i+1)=2*i+1+1 by omega,Window.spine_second]
    exact (pair_norm g p.near p.path (by omega : i ≤ j)).2 (by omega)

public lemma branch (l : 31 ≤ j) : Branch W (2*j+2) s := by
  refine ⟨g,by linarith [p.near.norm],by omega,fun i hi ↦ ?_,?_⟩
  · unfold Window.Z
    cases i with
    | zero =>
      rw [Window.spine_start]
      constructor <;> linarith [(start_norm g p.near).1,(start_norm g p.near).2]
    | succ i =>
      rw [Window.spine_second]
      have t := guards g p.near p.path i (by omega)
      exact ⟨t.1,by linarith [t.2]⟩
  · unfold Window.Z
    rw [Window.spine_second,p.path.hit]

public lemma V_pair (l : 31 ≤ j) (hi : i ≤ j) :
    ‖W.V s (2*(i+1))‖ ≤ 8*‖W.V s (2*i)‖ := by
  have r := (p.branch g l).annulus
  have t (k : ℕ) (hk : k < 2*j+2) : ‖W.factor s k‖ ≤ 201/100 * ‖W.Z s k‖ := by
    have b := (g.partial_close r.inside (r.square hk)).2
    have a := norm_sub_norm_le (W.alpha s (W.Z s k^2)) 1
    rw [norm_one] at a
    rw [Window.factor,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    change ‖W.alpha s (W.Z s k^2)‖ * (2*‖W.Z s k‖) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right (show ‖W.alpha s (W.Z s k^2)‖ ≤ 201/200 by
      linarith) (norm_nonneg (W.Z s k))]
  have v := p.pair g hi
  rw [show 2*(i+1)=2*i+1+1 by omega,Window.V_next,Window.V_next,norm_mul,norm_mul,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have a : ‖W.factor s (2*i)‖ ≤ 254/100 := by linarith [t (2*i) (by omega),v.1]
  have b : ‖W.factor s (2*i+1)‖ ≤ 308/100 := by linarith [t (2*i+1) (by omega),v.2]
  exact (mul_le_mul b a (norm_nonneg _) (by norm_num)).trans (by norm_num)

public lemma zoom (l : 31 ≤ j) : 1/(3*8^(2*j+2):ℝ) ≤ ‖(p.branch g l).run.τ‖ := by
  have r := (p.branch g l).annulus
  have v (k : ℕ) (t : k ≤ j+1) : ‖W.V s (2*k)‖ ≤ 101/100*8^k := by
    induction k with
    | zero => simpa using (g.V0 r.inside).2
    | succ k ih =>
      rw [pow_succ]
      linarith [p.V_pair g l (show k ≤ j by omega),ih (by omega)]
  have a := v (j+1) le_rfl
  rw [show 2*(j+1)=2*j+2 by omega] at a
  change _ ≤ ‖(W.V s (2*j+2))⁻¹ / W.U s (2*j+2)‖
  rw [norm_div,norm_inv,← one_div,← div_mul_eq_div_div]
  have n := norm_pos_iff.mpr (show W.U s (2*j+2) ≠ 0 from (p.branch g l).run.moves)
  have u : ‖W.U s (2*j+2)‖ ≤ 13/5 * (101/100*8^(j+1)) := by
    linarith [r.upper (le_refl (2*j+2))]
  apply one_div_le_one_div_of_le (mul_pos (r.V_pos le_rfl) n)
  apply (mul_le_mul a u n.le (by positivity)).trans
  rw [show 2*j+2=(j+1)*2 by omega,pow_mul]
  nlinarith [sq_nonneg ((8:ℝ)^(j+1))]

end Landing

end Imaginary

end
end MandelbrotArea.Periods.Renorm
