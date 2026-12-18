module

public import MandelbrotArea.BackwardTransport
public import MandelbrotArea.CubicOrbit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Measuring the loss of inverse radius at a critical image
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

@[expose] public def shell (w : ℂ) (R : ℝ) := R*(‖w‖+R)

public lemma shell_pos (w : ℂ) (p : 0 < R) : 0 < shell w R := by
  unfold shell
  positivity

public lemma shell_mono (w : ℂ) (p : 0 ≤ R) (l : R ≤ r) : shell w R ≤ shell w r :=
  mul_le_mul l (add_le_add_right l _) (by positivity) (p.trans l)

public lemma loss (w : ℂ) (p : 0 < R) (l : 0 < d) (a : d ≤ 1) {A B : ℝ}
    (q : 0 < A) (m : (1-d)*A ≤ 4*shell w (R*d)*B) :
    (shell w (R*d))⁻¹ ≤ (shell w R)⁻¹ + 8*B/A := by
  have u := shell_pos w p
  have v := shell_pos w (mul_pos p l)
  have e : shell w R - shell w (R*d) ≤ 2*(1-d)*shell w R := by
    have t := mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr a)) (norm_nonneg w)
    have y := mul_nonneg (sq_nonneg R) (sq_nonneg (1-d))
    unfold shell
    linarith only [t,y]
  rw [← sub_le_iff_le_add',inv_sub_inv v.ne' u.ne',div_le_div_iff₀ (mul_pos v u) q]
  refine (mul_le_mul_of_nonneg_right e q.le).trans ?_
  convert mul_le_mul_of_nonneg_left m (show 0 ≤ 2*shell w R by positivity) using 1 <;> ring

public lemma recenter (h : Pullback c w i R g) (l : x ∈ disk) (e : g x = c)
    (v : g 0 = quad c y) :
    (1-‖x‖)*‖y‖^2 * ‖dyn c (i+1)‖ ≤ 4*shell w (R*‖x‖) := by
  have t := mem_ball_zero_iff.mp l
  have p := h.pos
  have k := (recentered h.ana h.inj t).1
  rw [e,v,quad,add_sub_cancel_right,norm_pow] at k
  have m : (1-‖x‖)*‖y‖^2 ≤ ‖deriv g x‖*2*‖x‖ := by
    refine k.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) (norm_nonneg _)
  have f := h.slope l
  rw [e] at f
  change ‖dyn c i‖ * ‖deriv g x‖ = R at f
  have z : ‖critical i c‖ ≤ ‖w‖+R*‖x‖ := by
    have d := h.solves x l
    rw [e] at d
    rw [critical_eq,d]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  refine (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ 2*‖critical i c‖*‖dyn c i‖)).trans ?_
  calc
    _ = 4*R*‖x‖*‖critical i c‖ := by rw [← f]; ring
    _ ≤ 4*R*‖x‖*(‖w‖+R*‖x‖) := by gcongr
    _ = _ := by unfold shell; ring

end
end MandelbrotArea.Periods.Backward
