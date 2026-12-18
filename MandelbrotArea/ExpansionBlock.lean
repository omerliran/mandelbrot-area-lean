module

public import MandelbrotArea.BlockDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform transversality and the size of the new scales

Both partial derivatives grow at least geometrically. Neither estimate
uses information on parameter components or assumes real parameters.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window.Visit

variable {W : Window} {m : ℕ} {s : ℂ} (h : W.Visit m s) (g : W.Good)
include h g

private lemma orig :
    (99/100 ≤ ‖W.U s 0‖ ∧ ‖W.U s 0‖ ≤ 101/100) ∧
      99/100 ≤ ‖W.V s 0‖ ∧ ‖W.V s 0‖ ≤ 101/100 :=
  g.partial_bounds (by linarith [h.near.norm] : ‖s‖ ≤ 3) (by norm_num : ‖(0:ℂ)‖ ≤ 12)

private lemma data {i : ℕ} (hi : i ≤ m) :
    ‖W.beta s ((W.spine s 0 i)^2)‖ ≤ 101/100 ∧
    99/100*(2*‖W.spine s 0 i‖) ≤ ‖W.factor s i‖ := by
  have t := g.partial_bounds (by linarith [h.near.norm] : ‖s‖ ≤ 3)
    (by rw [norm_pow]; nlinarith [(h.range g hi).1,(h.range g hi).2] : ‖(W.spine s 0 i)^2‖ ≤ 12)
  refine ⟨t.1.2,?_⟩
  rw [factor,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact mul_le_mul_of_nonneg_right t.2.1 (by positivity)

public lemma expansion {i : ℕ} (hi : i ≤ m) : 49/20 ≤ ‖W.factor s i‖ := by
  linarith [(h.range g hi).1,(h.data g hi).2]

public lemma transversality {i : ℕ} (hi : i ≤ m+1) :
    ‖W.V s i‖+7/2 ≤ 5*‖W.U s i‖ := by
  induction i with
  | zero => linarith [(h.orig g).1.1,(h.orig g).2.2]
  | succ i ih =>
    specialize ih (by omega)
    have im : i ≤ m := by omega
    let a := W.beta s ((W.spine s 0 i)^2)
    let f := W.factor s i
    have e := norm_sub_le (a+f*W.U s i) a
    rw [add_sub_cancel_left,norm_mul] at e
    have b : ‖a‖ ≤ 101/100 := (h.data g im).1
    have p : 49/20 ≤ ‖f‖ := h.expansion g im
    rw [U_next,V_next,norm_mul]
    change ‖f‖*‖W.V s i‖+7/2 ≤ 5*‖a+f*W.U s i‖
    nlinarith [mul_le_mul_of_nonneg_left ih (norm_nonneg f)]

public lemma progress {i : ℕ} (hi : i ≤ m) :
    99/100*(10/3:ℝ)^i ≤ ‖W.V s i‖ := by
  induction i with
  | zero => simpa using (h.orig g).2.1
  | succ i ih =>
    have e : 10/3 ≤ ‖W.factor s i‖ := by
      linarith [(h.middle g hi).1,(h.data g (i := i) (by omega)).2]
    rw [V_next,norm_mul,pow_succ,mul_comm ((10/3:ℝ)^i),mul_left_comm]
    exact mul_le_mul e (ih (by omega)) (by positivity) (by positivity)

public theorem V_large : (10/3:ℝ)^m ≤ ‖W.V s (m+1)‖ := by
  rw [V_next,norm_mul]
  have e := mul_le_mul (h.expansion g (i := m) le_rfl) (h.progress g le_rfl)
    (by positivity) (by positivity)
  linarith [show 0 ≤ (10/3:ℝ)^m by positivity]

public theorem U_large : ‖W.V s (m+1)‖ ≤ 5*‖W.U s (m+1)‖ := by
  linarith [h.transversality g le_rfl]

end Window.Visit

end
end MandelbrotArea.Periods.Renorm
