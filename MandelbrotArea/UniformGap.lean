module

public import MandelbrotArea.RunMajorant
public import MandelbrotArea.FiniteTransversality
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A family criterion for the real coverage inequality

Long real renormalization periods with fixed separation before
the last visit and a common summable bound on the inverse derivatives
pass the gap test. Both constants can depend on the family.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

open SummableOrbit
variable {A : ℕ → ℝ} {δ K : ℝ}

public lemma total (r : Row x n) (s : Summable A) (p : ∀ i, 0 ≤ A i)
    (h : Dominated A x n) : weights x (n-1) ≤ ∑' i, A i := by
  rw [weights,Nat.sub_add_cancel r.pos]
  exact (Finset.sum_le_sum (fun i hi ↦ by
    rw [← norm_inv]; exact h _ (Finset.mem_range.mp hi))).trans (s.sum_le_tsum _ (fun i _ ↦ p i))

public lemma final_upper (r : Row x n) (h : Dominated A x n) :
    |Q x n| < (86/3)*A (n-1) := by
  have e := h (n-1) (Nat.sub_lt r.pos one_pos)
  rw [norm_inv] at e
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 86/3))
  rw [← div_eq_mul_inv,lt_div_iff₀ (norm_pos_iff.mpr r.dynamical)]
  exact r.derivative.2

public theorem family_gap (s : Summable A) (p : ∀ i, 0 ≤ A i) (b : 0 < δ) :
    ∃ N, ∀ x n, N ≤ n → Row x n → Dominated A x n → Away x n δ → Gap x n := by
  obtain ⟨d,v,F,f⟩ := uniform s p
  let K := 2+4096*(∑' i, A i)^2/d^2
  have a : 1 < K := by
    have w : 0 ≤ 4096*(∑' i, A i)^2/d^2 := by positivity
    unfold K; linarith
  have u : 0 < K := one_pos.trans a
  have y : 4096*(∑' i, A i)^2 < (K-1)*d^2 := by
    unfold K
    field_simp
    nlinarith [sq_pos_of_pos v]
  have l := (s.tendsto_atTop_zero.const_mul (86/3)).const_mul K
  rw [mul_zero,mul_zero] at l
  obtain ⟨G,g⟩ := eventually_atTop.1 (l.eventually_lt_const b)
  refine ⟨max F (G+1),fun x n e r h j ↦ ⟨K,a,fun i t o ↦ ?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (final_upper r h).le u.le).trans
      ((g (n-1) (by omega)).le.trans ((j i t o).trans (le_max_left _ _)))
  have z := f _ r.infinite.infinite.exceptional_mem n (by omega) h
  have nn : 0 ≤ weights x (n-1) := by unfold weights; positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn (total r s p h) 2)
    (by norm_num : (0:ℝ) ≤ 4096)).trans_lt (y.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ v.le z 2) (by linarith)))

public theorem long_gap (p : 0 < q) :
    ∃ N, ∀ x m, N ≤ m → Row x q → Row x (q*(m+2)) → Run x q m → Gap x (q*(m+2)) := by
  obtain ⟨A,s,u,a⟩ := majorant p
  obtain ⟨N,h⟩ := family_gap s u (clearance_pos q)
  refine ⟨N,fun x m e r t l ↦ ?_⟩
  have v := last r l t
  apply h x _ (e.trans ((show m ≤ m+2 by omega).trans (Nat.le_mul_of_pos_left _ p))) t
  · exact fun i hi ↦ a x m i r v hi
  · exact separated r v

end
end MandelbrotArea.Periods.Renorm.Kneading
