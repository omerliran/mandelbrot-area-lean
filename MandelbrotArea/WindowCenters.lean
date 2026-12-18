module

public import MandelbrotArea.Subwindow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The coverage inequality with an absolute constant in every window

The two partial derivatives of the flat return give exactly the
derivative of the multiplier multiplied by the parameter scale.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window

variable (W : Window)

public lemma beta_zero :
    W.beta 0 0 = deriv (critical (W.q-1)) W.a*W.t/W.r := by
  have a := (W.flat_entire (0,0)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))) rfl
  have d : HasDerivAt W.param W.t 0 := by
    unfold param
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul W.t).const_add W.a
  have e := ((critical_entire (W.q-1) (W.param 0)).hasDerivAt.comp 0 d).div_const W.r
  have eq : (fun z ↦ W.flat z 0) = fun z ↦ critical (W.q-1) (W.param z)/W.r := by
    ext z
    simp [flat,critical_eq]
  change HasDerivAt (fun z ↦ W.flat z 0) (W.beta 0 0) 0 at a
  rw [eq] at a
  rw [a.unique e]
  simp [param]

public lemma alpha_zero : W.alpha 0 0 = dyn W.a (W.q-1)*W.r := by
  have a := (W.flat_entire (0,0)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))) rfl
  have d : HasDerivAt (fun z : ℂ ↦ W.r^2*z + W.a) (W.r^2) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (W.r^2)).add_const W.a
  have e := ((state W.a W.a (W.q-1)).2.comp_of_eq 0 d (by simp)).div_const W.r
  change HasDerivAt (fun z ↦ W.flat 0 z) (W.alpha 0 0) 0 at a
  have f : W.param 0 = W.a := by simp [param]
  unfold flat at a
  rw [f] at a
  rw [a.unique e,dyn]
  have := W.rp
  field_simp

public lemma center_identity :
    centerDerivative W.a (W.q-1)*W.t = 2*W.alpha 0 0*W.beta 0 0 := by
  rw [alpha_zero,beta_zero,centerDerivative]
  have := W.rp
  field_simp

namespace Good

variable {W} (g : W.Good)
include g

public lemma center_eq : critical (W.q-1) W.a = 0 := by
  have t := W.orbit_eq 0 0
  rw [F,zero_pow (by decide : 2 ≠ 0),g.zero,mul_zero] at t
  rw [← zero_start,Nat.sub_add_cancel W.qp]
  simpa only [param,mul_zero,add_zero] using t

public lemma first {i : ℕ} (hi : i < W.q-1) : critical i W.a ≠ 0 := by
  have t := g.avoid 0 0 (by simp) (by simp) (i+1) (by omega) (by omega)
  simp only [param,mul_zero,add_zero,zero_start] at t
  exact norm_pos_iff.mp ((mul_pos (by norm_num) W.pos_r).trans t)

public lemma multiplier_bound : ‖centerDerivative W.a (W.q-1)‖*‖W.t‖ ≤ 21/10 := by
  rw [← norm_mul,center_identity,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have b := g.partial_bounds (by norm_num : ‖(0:ℂ)‖ ≤ 3) (by norm_num : ‖(0:ℂ)‖ ≤ 12)
  nlinarith [mul_le_mul b.2.2 b.1.2 (norm_nonneg _) (by norm_num)]

omit g in
@[expose] public def center (g : W.Good) : ↑centers := ⟨W.a,W.q-1,g.center_eq⟩

omit g in
@[expose] public def component (g : W.Good) := componentOf g.center

public lemma period_eq : period g.component = W.q := by
  have v := index_spec g.center
  have e : index g.center = W.q-1 := by
    apply le_antisymm
    · exact le_of_not_gt fun i ↦ v.2 _ i g.center_eq
    · exact le_of_not_gt fun i ↦ g.first i v.1
  change period g.component - 1 = W.q-1 at e
  have := W.qp
  have := period_pos g.component
  omega

public lemma central_eq : central g.component = g.center :=
  center_bijection.1 (central_spec g.component)

public lemma score_bound {c : ℂ} (b : c ∈ W.box) : score c g.component ≤ 40 := by
  rw [score,jac,g.period_eq,g.central_eq]
  change (dist c W.a * ‖centerDerivative W.a (W.q-1)‖)^2 ≤ _
  have t : dist c W.a * ‖centerDerivative W.a (W.q-1)‖ ≤ 63/10 := by
    linarith [mul_le_mul_of_nonneg_right (W.mem_scale b) (norm_nonneg (centerDerivative W.a (W.q-1))),
      g.multiplier_bound]
  exact (pow_le_pow_left₀ (by positivity) t 2).trans (by norm_num)

public theorem area_bound {c : ℂ} (b : c ∈ W.box) :
    dist c W.a ^ 2 * π ≤ 40*volume.real g.component.val := by
  apply (mul_le_mul_of_nonneg_left (center_estimate g.component).2 (sq_nonneg _)).trans
  rw [← mul_assoc,← mul_pow]
  have e := g.score_bound b
  rw [score,g.central_eq] at e
  exact mul_le_mul_of_nonneg_right e measureReal_nonneg

end Good
end Window

end
end MandelbrotArea.Periods.Renorm
