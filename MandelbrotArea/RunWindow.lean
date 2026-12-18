module

public import MandelbrotArea.RunCenter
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
# The next good window

A block may leave the central disk in any direction. The relative
error estimate keeps each earlier visit outside the new central
disk, even for nonuniform expansion.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


/-- A refinement carries the original parameter along with all
intermediate phase bounds. -/
public structure Refinement (c : ℂ) (W Y : Window) (m : ℕ) : Prop where
  positive : 0 < m
  periods : Y.q = W.q*(m+1)
  child : Y.Good
  contains : c ∈ Y.box
  control : ∀ k ≤ m, MapsTo ((quad c)^[W.q*k]) Y.phase W.phase

namespace Run

variable {W : Window} {A : Run W} {w z e : ℂ}

public lemma block (A : Run W) (e w z : ℂ) (k : ℕ) :
    (quad ((A.sub e).param w))^[W.q*k] ((A.sub e).r*z) =
      W.r * (W.F (A.s + A.τ*(e+w)))^[k] (A.ρ*z) := by
  rw [param_sub,← W.orbit_blocks]
  change (quad _)^[W.q*k] (W.r*A.ρ*z) = _
  rw [mul_assoc]

namespace Admissible
variable (h : A.Admissible)
include h

public lemma transit (p : ‖w‖ ≤ 7) (q : ‖z‖ ≤ 3) {i : ℕ} (u : i ≤ A.m) :
    ‖(W.F (A.s + A.τ*w))^[i] (A.ρ*z)‖ ≤ 3 ∧
    (0 < i → 3*‖A.ρ‖ < ‖(W.F (A.s + A.τ*w))^[i] (A.ρ*z)‖) := by
  cases i with
  | zero =>
    rw [iterate_zero_apply,norm_mul]
    exact ⟨by nlinarith [h.rho_tiny,A.rho_pos],fun l ↦ (lt_irrefl _ l).elim⟩
  | succ i =>
    rw [← Window.spine_sq,mul_pow]
    have t := h.displaced p (show ‖z^2‖ ≤ 16 by rw [norm_pow]; nlinarith [norm_nonneg z]) (i := i)
      (Nat.le_of_succ_le u)
    unfold diff at t
    let x := W.spine (A.s+A.τ*w) (A.ρ^2*z^2) i
    have a := norm_sub_norm_le x (W.Z A.s i)
    have b := norm_sub_norm_le (W.Z A.s i) x
    rw [norm_sub_rev] at b
    change ‖x-W.Z A.s i‖ ≤ _ at t
    change ‖x‖ ≤ _ ∧ (_ → _ < ‖x‖)
    refine ⟨by linarith [h.tiny u,A.bounded i u],fun _ ↦ ?_⟩
    linarith [h.relative u,h.away i u,A.rho_pos]

variable (k : ‖e‖ ≤ 3)
include k

public lemma avoid (p : ‖w‖ ≤ 4) (q : ‖z‖ ≤ 3) {i : ℕ} (u : 0 < i)
    (l : i < (A.sub e).q) :
    3*‖(A.sub e).r‖ < ‖(quad ((A.sub e).param w))^[i] ((A.sub e).r*z)‖ := by
  have m : ‖e+w‖ ≤ 7 := (norm_add_le _ _).trans (by linarith)
  have f : i/W.q < A.m+1 := (Nat.div_lt_iff_lt_mul W.qp).mpr (by rw [Nat.mul_comm]; exact l)
  have t := h.transit m q (Nat.le_of_lt_succ f)
  have d := Nat.mod_lt i W.qp
  have a := (Nat.mod_add_div i W.q).symm
  rw [a,iterate_add_apply,block,param_sub,show (A.sub e).r = W.r*A.ρ from rfl,norm_mul]
  rcases Nat.eq_zero_or_pos (i%W.q) with b|b
  · have y : 0 < i/W.q := by
      by_contra! v
      rw [b,Nat.eq_zero_of_le_zero v,mul_zero,zero_add] at a
      omega
    rw [b,iterate_zero_apply,norm_mul,mul_left_comm]
    exact mul_lt_mul_of_pos_left (t.2 y) W.pos_r
  · exact lt_trans (show 3*(‖W.r‖*‖A.ρ‖) < 3*‖W.r‖ by
      nlinarith [mul_le_mul_of_nonneg_left h.rho_tiny W.pos_r.le,W.pos_r])
      (A.good.avoid _ _ ((h.enlarged m).trans (by norm_num)) t.1 _ b d)

public theorem good_sub (r : A.localMap e 0 = 0) : (A.sub e).Good := by
  refine ⟨?_,fun _ _ p q ↦ h.approx k r p q,fun _ _ p q _ u l ↦ h.avoid k p q u l⟩
  rw [flat_sub,add_zero,r]

public theorem refinement (r : A.localMap e 0 = 0) :
    Refinement (W.param A.s) W (A.sub e) A.m := by
  refine ⟨A.pos,rfl,h.good_sub k r,A.contains e k,?_⟩
  intro i u x hx
  obtain ⟨z,q,rfl⟩ := (A.sub e).phase_iff.mp hx
  change (quad _)^[W.q*i] (W.r*A.ρ*z) ∈ W.phase
  have t := h.transit (by norm_num : ‖(0:ℂ)‖ ≤ 7) q u
  rw [mul_zero,add_zero] at t
  rw [mul_assoc,W.orbit_blocks]
  exact W.phase_iff.mpr ⟨_,t.1,rfl⟩

omit k in
public theorem refine_window : ∃ Y, Refinement (W.param A.s) W Y A.m := by
  obtain ⟨e,a,b⟩ := h.root
  exact ⟨_,h.refinement a b⟩

end Admissible

end Run

end
end MandelbrotArea.Periods.Renorm
