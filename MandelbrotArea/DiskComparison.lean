module

public import MandelbrotArea.ParameterDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz

/-!
# Finding a center from a disk estimate

Compare the parameter polynomial to its linear part on a circle of
twice the Newton length. Use the bound on the disk of twice that
radius to estimate the parameter derivative at the center obtained.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Protected

variable {c w : ℂ} {n : ℕ} {r R : ℝ} (h : Protected c n r R)
include h

public lemma taylor (hw : dist w c < r) :
    ‖critical n w - critical n c - deriv (critical n) c * (w-c)‖ ≤
      R*(dist w c)^2/r^2 := by
  by_cases e : w = c
  · have p := h.Rp
    simp [e]
  let F := fun z : ℂ ↦ critical n (c+z*(w-c)) - critical n c
  have a (z : ℂ) : AnalyticAt ℂ F z :=
    (((critical_entire n).analyticAt _).comp
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))).sub analyticAt_const
  have b : 0 < dist w c := dist_pos.mpr e
  have t := twice_schwarz ((one_lt_div b).mpr hw) a (by simp [F])
    (B := R/2) (fun z hz ↦ h.bound _ (by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,← dist_eq_norm]
      exact (lt_div_iff₀ b).mp hz))
  have d : deriv F 0 = deriv (critical n) c * (w-c) := by
    have g := ((hasDerivAt_id' (0:ℂ)).mul_const (w-c)).const_add c
    have v := (((critical_entire n _).hasDerivAt.comp 0 g).sub_const (critical n c)).deriv
    simpa only [F,comp_def,zero_mul,add_zero,one_mul] using v
  rw [d,show F 1 = critical n w-critical n c by simp [F],div_pow,div_div_eq_mul_div] at t
  exact t.trans_eq (by ring)

variable {m : ℝ} (mp : 0 < m) (dbl : 2*m < r)
    (lin : ‖deriv (critical n) c‖*m = 2*‖critical n c‖)
    (err : R*(2*m)^2 < ‖critical n c‖*r^2)
include mp dbl lin err

public theorem locate : ∃ w ∈ closedBall c m, critical n w = 0 := by
  apply Return.zero_of_comparison (G := fun z ↦ deriv (critical n) c*(z-c)) mp
    (critical_entire n) (by fun_prop) (mem_closedBall_self mp.le) (by simp)
  intro w hw
  rw [mem_sphere] at hw
  have t := h.taylor (show dist w c < r by linarith)
  rw [hw] at t
  have b : R*m^2/r^2 < ‖critical n c‖ := by
    rw [div_lt_iff₀ (sq_pos_of_pos h.rp)]
    linarith [mul_nonneg h.Rp.le (sq_nonneg m)]
  have k := norm_sub_norm_le (critical n w - deriv (critical n) c*(w-c)) (critical n c)
  rw [sub_right_comm] at k
  rw [norm_mul (deriv (critical n) c),← dist_eq_norm w c,hw,lin]
  linarith

omit mp in
public lemma near (hw : dist w c < 2*m) : ‖critical n w‖ ≤ 6*‖critical n c‖ := by
  have t := h.taylor (hw.trans dbl)
  have b : R*(dist w c)^2/r^2 ≤ ‖critical n c‖ := by
    rw [div_le_iff₀ (sq_pos_of_pos h.rp)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hw.le 2) h.Rp.le).trans err.le
  have l := norm_sub_norm_le (critical n w - critical n c) (deriv (critical n) c*(w-c))
  rw [norm_mul,← dist_eq_norm w c] at l
  linarith [norm_sub_norm_le (critical n w) (critical n c),
    mul_le_mul_of_nonneg_left hw.le (norm_nonneg (deriv (critical n) c))]

public lemma slope (hw : w ∈ closedBall c m) (e : critical n w = 0) :
    ‖deriv (critical n) w‖ * m ≤ 6*‖critical n c‖ := by
  have b : MapsTo (critical n) (ball w m) (closedBall (critical n w) (6*‖critical n c‖)) := by
    rw [e]
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    apply h.near dbl lin err
    linarith [dist_triangle x w c,mem_ball.mp hx,mem_closedBall.mp hw]
  exact (le_div_iff₀ mp).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    (critical_entire n).differentiableOn b mp)

public theorem score_bound : ∃ C : ↑components, period C = n+1 ∧
    dist c (central C).val ≤ m ∧ score c C ≤ (288*‖dyn c (n+1)‖)^2 := by
  obtain ⟨w,hw,e⟩ := h.locate mp dbl lin err
  have wv := mem_closedBall.mp hw
  have b := mem_ball.mpr (show dist w c < r by linarith)
  obtain ⟨C,k,f,j⟩ := Return.component e (h.first w b)
  refine ⟨C,k,by rw [f,dist_comm]; exact wv,?_⟩
  rw [score,j,f,dist_comm]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [centerDerivative,norm_mul,norm_mul,dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have u := (mul_le_mul_of_nonneg_left wv (norm_nonneg (deriv (critical n) w))).trans
    (h.slope mp dbl lin err hw e)
  have v := mul_le_mul (h.derivative w b) u (by positivity) (by positivity)
  linarith

end Protected

end
end MandelbrotArea.Periods.Renorm
