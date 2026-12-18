module

public import MandelbrotArea.CircleDissipation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Triangular form of the resolvent

Every recursive call uses a strictly smaller index. Only strictly positive
frequencies of the input are used.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


public lemma state_formula (f : ℕ → ℂ) (w : Phase) (n : ℕ) :
    state f w n = ∑ j ∈ Finset.range n, w.val^(n-j) * f j := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state,ih,Finset.sum_range_succ,mul_add,Finset.mul_sum,Nat.add_sub_cancel_left,pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show n+1-j = n-j+1 by omega,pow_succ]
    ring

@[expose] public def Distribution.coefficient (D : Distribution) (k : ℕ) : ℂ :=
  -2 * ∑' w : Phase, w.val^k * (D.weight w:ℂ)

public lemma Distribution.expansion (D : Distribution) (f : ℕ → ℂ) (n : ℕ) :
    -2 * D.mix f n = ∑ j ∈ Finset.range n, D.coefficient (n-j) * f j := by
  let g := fun (j : ℕ) (w : Phase) ↦ (D.weight w:ℂ) * (w.val^(n-j) * f j)
  have s (j : ℕ) : Summable (g j) := by
    apply D.bounded (K := ‖f j‖)
    intro w
    rw [norm_mul,norm_pow,w.property,one_pow,one_mul]
  have e : D.mix f n = ∑ j ∈ Finset.range n, ∑' w, g j w := by
    rw [← Summable.tsum_finsetSum (fun j _ ↦ s j)]
    exact tsum_congr fun w ↦ by simp only [g,state_formula,Finset.mul_sum]
  rw [e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient,mul_assoc,← tsum_mul_right]
  congr 1
  exact tsum_congr fun w ↦ by unfold g; ring

@[expose] public def response (C : ℝ) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (∑ i ∈ Finset.range (k+1),
      if _ : i < k+1 then s (k+1-i) * response C s i else 0) / C
termination_by k => k

public lemma response_step (C : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    response C s (k+1) =
      (∑ i ∈ Finset.range (k+1), s (k+1-i) * response C s i) / C := by
  rw [response]
  congr 1
  exact Finset.sum_congr rfl fun i l ↦ by rw [dite_eq_left (Finset.mem_range.mp l)]

public theorem response_impulse (p : D.mass < C) {s : ℕ → ℝ}
    (b : ∀ k, 0 < k → D.coefficient k = (s k:ℂ)) :
    Impulse D C (fun n ↦ (response C s n:ℂ)) := by
  refine ⟨p,by simp [response],?_⟩
  intro n
  have v := D.mass_nonneg.trans_lt p
  have e := D.expansion (fun i ↦ (response C s i:ℂ)) (n+1)
  rw [Finset.sum_congr (g := fun i ↦ (s (n+1-i):ℂ) * (response C s i:ℂ)) rfl
    (fun i l ↦ by rw [b _ (by have := Finset.mem_range.mp l; omega)])] at e
  rw [Distribution.drive,response_step,Complex.ofReal_div,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul] at *
  rw [mul_div_cancel₀ _ (by exact_mod_cast v.ne' : (C:ℂ) ≠ 0)]
  linear_combination -e

public lemma real_energy {g : ℕ → ℝ} (h : Impulse D C (fun n ↦ (g n:ℂ))) :
    HasSum (fun n ↦ (g n)^2) (C / (C-D.mass)) := by
  have t := h.square_sum.hasSum
  rw [h.energy_identity] at t
  simpa [Real.norm_eq_abs,sq_abs] using t

end
end MandelbrotArea.Periods.Resolvent
