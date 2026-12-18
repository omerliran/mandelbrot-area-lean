module

public import MandelbrotArea.AlternatingPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One absolutely convergent zeta sum for a weighted zero set

The sign is independent of the polynomial and the dimension.
Absolute convergence justifies taking the two integer sums first.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section

open MvPolynomial PolynomialGrid

variable {ι : Type} {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

public lemma amount_le (t : ℤ) : amount t ≤ 8*π^4/729 + 2*π^2 := by
  unfold amount
  split_ifs with j
  · exact le_add_of_nonneg_right (by positivity)
  have u : 1 ≤ (t:ℝ)^2 := by
    have v := sq_pos_of_ne_zero j
    exact_mod_cast (show 1 ≤ t^2 by omega)
  exact le_add_of_nonneg_of_le (by positivity)
    (div_le_self (by positivity) (by linarith))

@[expose] public def bound := 2*(8*π^4/729 + 2*π^2)*(π^2/27)

public theorem cell_le (t : ℤ) : (∑' u, cell t u) ≤ bound := by
  rw [(absolute t).tsum_eq,bound]
  exact mul_le_mul_of_nonneg_right
    (by linarith [amount_le t,amount_le (2*t),show 0 ≤ 8*π^4/729 + 2*π^2 by positivity])
    (by positivity)

variable [Fintype ι]

public theorem summable (h : Summable (PolynomialGrid.weight p i)) :
    Summable (term (poly p i)) := by
  rw [summable_prod_of_nonneg]
  · constructor
    · intro x
      simp_rw [reciprocal_eq]
      exact (absolute _).summable.div_const _
    · refine ((damping_sum h).mul_left bound).of_nonneg_of_le ?_ ?_
      · intro x
        refine tsum_nonneg fun u ↦ ?_
        rw [reciprocal_eq]
        exact div_nonneg (nonnegative _ _) (damping_pos _ _ _).le
      · intro x
        simp_rw [reciprocal_eq]
        rw [tsum_div_const,mul_one_div]
        exact div_le_div_of_nonneg_right (cell_le _) (damping_pos _ _ _).le
  · rintro ⟨x,u⟩
    rw [Pi.zero_apply,reciprocal_eq]
    exact div_nonneg (nonnegative _ _) (damping_pos _ _ _).le

public theorem sum (h : HasSum (PolynomialGrid.weight p i) S) :
    HasSum (twisted (poly p i)) (scale*S) := by
  have s : Summable (twisted (poly p i)) := by
    apply (summable h.summable).of_norm_bounded
    rintro ⟨x,u⟩
    have b : 0 ≤ term (poly p i) (x,u) := by
      rw [reciprocal_eq]
      exact div_nonneg (nonnegative _ _) (damping_pos _ _ _).le
    rw [twisted,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg b]
    unfold sign
    split <;> simp
  have t (x) : HasSum (fun u ↦ twisted (poly p i) (x,u))
      (scale * PolynomialGrid.weight p i x) := by
    have k := (sieve (evalZ p x)).div_const (damping p i x)
    have l : (if evalZ p x=0 then scale else 0)/damping p i x =
        scale * PolynomialGrid.weight p i x := by
      unfold PolynomialGrid.weight damping
      split_ifs with u <;> simp [u,div_eq_mul_inv]
    rw [l] at k
    exact k.congr_fun fun u ↦ by rw [twisted,reciprocal_eq,mul_div_assoc]
  rw [← (s.hasSum.prod_fiberwise t).unique (h.mul_left _)]
  exact s.hasSum

end
end MandelbrotArea.AlternatingZeta
