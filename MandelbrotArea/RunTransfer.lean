module

public import MandelbrotArea.BlockData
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
# Comparing intrinsic and window coordinates

The scale factors in the two systems cancel. The remaining factors
are the initial partial derivatives, both within one percent of one
in modulus.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


open BlockData

namespace Run

variable {W : Window} (A : Run W)

public lemma clock (i : ℕ) :
    H (W.param A.s) W.q i = ‖W.V A.s i‖ / ‖W.V A.s 0‖ :=
  (eq_div_iff (A.good.vpos A.inside).ne').mpr (A.good.factors A.inside _)

public lemma velocity :
    deriv (critical (W.q*(A.m+1)-1)) (W.param A.s) ≠ 0 := by
  intro e
  have h := A.moves
  rw [Window.U_original,e,zero_mul,zero_div] at h
  exact h rfl

public lemma L_identity (i : ℕ) :
    P (W.param A.s) W.q A.m i = ‖W.V A.s 0‖ * A.L i := by
  rw [P,A.clock,A.clock,L,ρ,norm_inv]
  have := A.good.vpos A.inside
  have := norm_pos_iff.mpr (A.active _ le_rfl)
  field_simp

public lemma U_identity (i : ℕ) :
    J (W.param A.s) W.q A.m i = ‖W.V A.s 0‖ * (‖A.τ‖ * ‖W.U A.s i‖) := by
  rw [J,A.clock,τ,ρ,Window.U_original,Window.U_original,norm_div,norm_inv,
    norm_div,norm_div,norm_mul,norm_mul]
  have a := A.good.vpos A.inside
  have b := norm_pos_iff.mpr (A.active _ le_rfl)
  have f := norm_pos_iff.mpr A.velocity
  have t := W.pos_t
  have r := W.pos_r
  field_simp

public lemma L_compare (i : ℕ) : P (W.param A.s) W.q A.m i ≤ 2*A.L i := by
  rw [A.L_identity]
  exact mul_le_mul_of_nonneg_right ((A.good.V0 A.inside).2.trans (by norm_num)) (A.L_nn i)

public lemma D_compare (i : ℕ) : A.D i ≤ 2*amount (W.param A.s) W.q A.m i := by
  rw [amount,A.L_identity,A.U_identity,A.U_identity,D]
  have u := (A.good.U0 A.inside).1
  have v := (A.good.V0 A.inside).1
  have l := mul_le_mul v u (by norm_num : (0:ℝ) ≤ 99/100) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_right l A.tau_pos.le,
    mul_le_mul_of_nonneg_right v (A.L_nn i),
    mul_le_mul_of_nonneg_right v (mul_nonneg A.tau_pos.le (norm_nonneg (W.U A.s i))),
    A.L_nn i,A.tau_pos,mul_nonneg A.tau_pos.le (norm_nonneg (W.U A.s i))]

private lemma term_compare (i : ℕ) {j : ℕ} (p : j ≤ A.m) :
    A.D i^2 / A.L j ≤ 8 * (amount (W.param A.s) W.q A.m i ^ 2 / P (W.param A.s) W.q A.m j) := by
  have b := pow_le_pow_left₀ (A.D_nn i) (A.D_compare i) 2
  have d : 0 < P (W.param A.s) W.q A.m j := by
    rw [A.L_identity]; exact mul_pos (A.good.vpos A.inside) (A.L_pos p)
  rw [← mul_div_assoc,div_le_div_iff₀ (A.L_pos p) d]
  exact (mul_le_mul b (A.L_compare j) d.le (sq_nonneg _)).trans_eq (by ring)

public theorem load_compare :
    A.E A.m ≤ 8 * load (P (W.param A.s) W.q A.m) (amount (W.param A.s) W.q A.m) A.m := by
  rw [E,load,load,mul_add,Finset.mul_sum]
  exact add_le_add (A.term_compare _ (Nat.zero_le _))
    (Finset.sum_le_sum fun i hi ↦ A.term_compare _ (Finset.mem_range.mp hi))

public lemma separation (i : ℕ)
    (h : 10 ≤ ‖mark (W.param A.s) W.q (i+1)‖ * H (W.param A.s) W.q A.m) :
    10*‖A.ρ‖ ≤ ‖W.Z A.s i‖ := by
  rw [Window.position,mul_comm _ ‖W.Z A.s i‖,mul_assoc,mul_comm ‖W.V A.s 0‖,
    A.good.factors A.inside] at h
  rwa [ρ,norm_inv,← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr (A.active _ le_rfl))]

end Run

end
end MandelbrotArea.Periods.Renorm
