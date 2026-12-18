module

public import MandelbrotArea.RunError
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
# Recentring a complex return

The rescaled parameter map at the given parameter is close to an
affine function with unit slope. The maximum modulus principle gives
a nearby zero. The same calculation controls the whole new window.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Run

variable {W : Window} (A : Run W)

@[expose] public def value := W.V A.s A.m * W.Z A.s A.m

@[expose] public def localMap (w u : ℂ) :=
  W.spine (A.s + A.τ*w) (A.ρ^2*u) A.m / A.ρ

public lemma affine (w u : ℂ) :
    A.localMap w u - (A.value + (w+u)) = A.error w u A.m / A.ρ := by
  have e := A.active _ le_rfl
  have k := A.moves
  unfold localMap value error diff τ ρ
  field_simp
  ring

public lemma local_entire : Differentiable ℂ (fun w ↦ A.localMap w 0) := by
  intro z
  exact (((W.spine_entire A.m _).comp
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).prod
      analyticAt_const)).differentiableAt).div_const A.ρ

@[expose] public def sub (e : ℂ) : Window where
  a := W.param (A.s+A.τ*e)
  t := W.t*A.τ
  r := W.r*A.ρ
  q := W.q*(A.m+1)
  tp := mul_ne_zero W.tp A.tau_ne
  rp := mul_ne_zero W.rp A.rho_ne
  qp := Nat.mul_pos W.qp (Nat.succ_pos _)

public lemma param_sub (e w : ℂ) :
    (A.sub e).param w = W.param (A.s + A.τ*(e+w)) := by
  simp only [sub,Window.param]
  ring

public lemma flat_sub (e w u : ℂ) : (A.sub e).flat w u = A.localMap (e+w) u := by
  rw [localMap,← mul_div_mul_left _ _ W.rp,W.spine_orbit,Window.flat,param_sub]
  simp only [sub,mul_pow,mul_assoc]

public lemma contains (e : ℂ) (k : ‖e‖ ≤ 3) : W.param A.s ∈ (A.sub e).box := by
  refine ⟨-e,mem_closedBall_zero_iff.mpr (by rwa [norm_neg]),?_⟩
  rw [param_sub,add_neg_cancel,mul_zero,add_zero]

namespace Admissible

variable {A} (h : A.Admissible)
include h

public lemma linearization {w u : ℂ} (p : ‖w‖ ≤ 7) (q : ‖u‖ ≤ 16) :
    ‖A.localMap w u - (A.value + (w+u))‖ ≤ 1/10000 := by
  rw [affine,norm_div,div_le_iff₀ A.rho_pos]
  have b := h.taylor p q le_rfl
  rw [L_last] at b
  linarith [mul_le_mul_of_nonneg_left h.small A.rho_pos.le]

public theorem root : ∃ e, ‖e‖ ≤ 3 ∧ A.localMap e 0 = 0 := by
  have v : ‖A.value‖ ≤ 5/2 := A.last
  have p : -A.value ∈ closedBall (0:ℂ) 3 := by
    rw [mem_closedBall_zero_iff,norm_neg]
    linarith
  obtain ⟨e,a,b⟩ := Return.zero_of_comparison (G := fun z ↦ A.value+z) (by norm_num)
    A.local_entire (by fun_prop) p (add_neg_cancel A.value) (by
      intro z hz
      rw [mem_sphere,dist_zero_right] at hz
      have k := h.linearization (show ‖z‖ ≤ 7 by linarith) (by norm_num : ‖(0:ℂ)‖ ≤ 16)
      rw [add_zero] at k
      have t := norm_sub_le (A.value+z) A.value
      rw [add_sub_cancel_left] at t
      linarith)
  exact ⟨e,mem_closedBall_zero_iff.mp a,b⟩

variable {e : ℂ} (k : ‖e‖ ≤ 3)
include k

public lemma approx (z : A.localMap e 0 = 0) {w u : ℂ} (p : ‖w‖ ≤ 4) (q : ‖u‖ ≤ 16) :
    ‖(A.sub e).err (w,u)‖ ≤ 1/1000 := by
  have a := h.linearization (k.trans (by norm_num : (3:ℝ) ≤ 7)) (by norm_num : ‖(0:ℂ)‖ ≤ 16)
  rw [z,zero_sub,norm_neg,add_zero] at a
  have b := h.linearization ((norm_add_le e w).trans (show ‖e‖+‖w‖ ≤ 7 by linarith)) q
  rw [Window.err,flat_sub,show A.localMap (e+w) u - (w+u) =
    A.localMap (e+w) u - (A.value + (e+w+u)) + (A.value+e) by ring]
  apply (norm_add_le _ _).trans
  linarith

end Admissible
end Run

end
end MandelbrotArea.Periods.Renorm
