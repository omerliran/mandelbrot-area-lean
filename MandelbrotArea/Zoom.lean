module

public import MandelbrotArea.ScaleError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Renormalized parameter and phase scales

The next return is conjugated by an affine change in parameter and a
linear change in the dynamical plane. The new maps are actual iterates
of the original family. Only the estimates use the Taylor approximation.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

public structure Step (W : Window) where
  m : ℕ
  s : ℂ
  good : W.Good
  land : W.Landing m s
  long : 64 ≤ m

namespace Step

variable {W : Window} (A : Step W)

@[expose] public def ρ : ℂ := (W.V A.s (A.m+1))⁻¹
@[expose] public def τ : ℂ := A.ρ / W.U A.s (A.m+1)

public lemma V_ne : W.V A.s (A.m+1) ≠ 0 :=
  norm_pos_iff.mp ((by positivity : 0 < (10/3:ℝ)^A.m).trans_le (A.land.visit.V_large A.good))

public lemma U_ne : W.U A.s (A.m+1) ≠ 0 := norm_pos_iff.mp (by
  linarith [norm_pos_iff.mpr A.V_ne,A.land.visit.U_large A.good])

public lemma rho_ne : A.ρ ≠ 0 := inv_ne_zero A.V_ne
public lemma tau_ne : A.τ ≠ 0 := div_ne_zero A.rho_ne A.U_ne

public lemma rho_bound : ‖A.ρ‖ ≤ (3/10:ℝ)^A.m := by
  rw [ρ,norm_inv,show (3/10:ℝ)=(10/3)⁻¹ by norm_num,inv_pow]
  exact inv_anti₀ (by positivity) (A.land.visit.V_large A.good)

public lemma tau_bound : ‖A.τ‖ ≤ 5*‖A.ρ‖^2 := by
  have p := norm_pos_iff.mpr A.U_ne
  have q := norm_pos_iff.mpr A.V_ne
  rw [τ,norm_div,ρ,norm_inv]
  field_simp
  linarith [A.land.visit.U_large A.good]

public lemma small : ‖A.ρ‖ ≤ 1/100 := A.rho_bound.trans (zoom_small A.long)

public lemma room : 20*‖A.ρ‖^2 < radius A.m :=
  zoom_room A.long (norm_pos_iff.mpr A.rho_ne) A.rho_bound

public lemma shifted {w : ℂ} (hw : ‖w‖ ≤ 4) : ‖A.τ*w‖ ≤ radius A.m := by
  rw [norm_mul]
  nlinarith [A.room,mul_le_mul_of_nonneg_left hw (norm_nonneg A.τ),A.tau_bound]

public lemma inner {u : ℂ} (hu : ‖u‖ ≤ 16) : ‖A.ρ^2*u‖ ≤ radius A.m := by
  rw [norm_mul,norm_pow]
  nlinarith [A.room,mul_le_mul_of_nonneg_left hu (sq_nonneg ‖A.ρ‖)]

@[expose] public def child : Window where
  a := W.param A.s
  t := W.t * A.τ
  r := W.r * A.ρ
  q := W.q * (A.m+2)
  tp := mul_ne_zero W.tp A.tau_ne
  rp := mul_ne_zero W.rp A.rho_ne
  qp := Nat.mul_pos W.qp (by omega)

public lemma param_child (w : ℂ) : A.child.param w = W.param (A.s+A.τ*w) := by
  simp only [child,Window.param]
  ring

public lemma flat_child (w u : ℂ) :
    A.child.flat w u = W.spine (A.s+A.τ*w) (A.ρ^2*u) (A.m+1) / A.ρ := by
  let s := A.s+A.τ*w
  let z := W.flat s (A.ρ^2*u)
  have r := W.orbit_blocks s z (A.m+1)
  have hz : W.r*z = (quad (W.param s))^[W.q-1] ((W.r*A.ρ)^2*u+W.param s) := by
    unfold z Window.flat
    rw [mul_div_cancel₀ _ W.rp, mul_pow, mul_assoc]
  rw [hz,← iterate_add_apply] at r
  have q : W.q * (A.m+1) + (W.q-1) = A.child.q-1 := by
    change _ = W.q*(A.m+2)-1
    rw [Nat.mul_succ W.q (A.m+1)]
    have := W.qp
    omega
  rw [q] at r
  rw [Window.flat,A.param_child]
  change (quad (W.param s))^[A.child.q-1] ((W.r*A.ρ)^2*u+W.param s) / (W.r*A.ρ) =
    (W.F s)^[A.m+1] z / A.ρ
  rw [r]
  have p := W.rp
  have q' := A.rho_ne
  field_simp

public lemma normal_deriv (w u : ℂ) :
    HasDerivAt (fun z : ℂ ↦ W.spine (A.s+z*(A.τ*w)) (z*(A.ρ^2*u)) (A.m+1))
      (A.ρ*(w+u)) 0 := by
  have e := W.dir A.s (A.m+1) (A.τ*w) (A.ρ^2*u)
  refine e.congr_deriv ?_
  rw [linear_expand]
  change W.U A.s (A.m+1)*(A.τ*w)+W.V A.s (A.m+1)*(A.ρ^2*u) = _
  have p := A.V_ne
  have q := A.U_ne
  unfold τ ρ
  field_simp

public theorem approximate {w u : ℂ} (hw : ‖w‖ ≤ 4) (hu : ‖u‖ ≤ 16) :
    ‖A.child.err (w,u)‖ ≤ 1/1000 := by
  let D := radius A.m/(20*‖A.ρ‖^2)
  have p := norm_pos_iff.mpr A.rho_ne
  have d : 1 < D := (one_lt_div (by positivity : 0 < 20*‖A.ρ‖^2)).mpr A.room
  let G (z : ℂ) := W.spine (A.s+z*(A.τ*w)) (z*(A.ρ^2*u)) (A.m+1)
  have an (z : ℂ) : AnalyticAt ℂ G z :=
    (W.spine_entire _ _).comp ((analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
      (analyticAt_id.mul analyticAt_const))
  have e : G 0 = 0 := by simpa only [G,zero_mul,add_zero] using A.land.finish
  have b (z : ℂ) (hz : ‖z‖ < D) : ‖G z‖ ≤ 1 := by
    have v := (lt_div_iff₀ (by positivity : 0 < 20*‖A.ρ‖^2)).mp hz
    apply A.land.bounded A.good
    · rw [norm_mul,norm_mul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)) v.le
      nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg A.τ),A.tau_bound]
    · rw [norm_mul,norm_mul,norm_pow]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)) v.le
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ‖A.ρ‖)]
  have t := twice_schwarz d an e b
  rw [show deriv G 0 = A.ρ*(w+u) from (A.normal_deriv w u).deriv] at t
  change ‖A.child.flat w u-(w+u)‖ ≤ _
  rw [flat_child,show W.spine (A.s+A.τ*w) (A.ρ^2*u) (A.m+1) = G 1 by simp [G],
    div_sub' A.rho_ne,norm_div]
  exact (div_le_div_of_nonneg_right t p.le).trans (zoom_error A.long p A.rho_bound)

end Step

end
end MandelbrotArea.Periods.Renorm
