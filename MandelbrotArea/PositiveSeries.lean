module

public import MandelbrotArea.PositiveForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Interchanging the lattice and translation sums

The majorant is a product of the damping series and the reciprocal
quadratic series. Their convergence is independent of the subsequent
cancellation.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open PolynomialGrid MvPolynomial

variable {ι : Type} [Fintype ι]


variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

open Form (straight shifted)

public theorem Form.absolute (b : Form) (h : Summable (PolynomialGrid.weight p i)) :
    Summable (coefficient (b.poly p i)) := by
  rw [← sections.symm.summable_iff]
  have v := (damping_sum h).mul_of_nonneg even_sum
    (fun j ↦ one_div_nonneg.mpr (damping_pos p i j).le) (fun _ ↦ by unfold even; positivity)
  refine v.of_nonneg_of_le ?_ ?_
  · rintro ⟨x,k⟩
    rw [b.value]
    exact div_nonneg (b.bound _ k).1 (damping_pos _ _ _).le
  · rintro ⟨x,k⟩
    rw [b.value,one_div,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (b.bound _ k).2 (damping_pos _ _ _).le

public theorem combined (h : HasSum (PolynomialGrid.weight p i) S) :
    HasSum (fun y ↦ coefficient (straight.poly p i) y - 2*coefficient (shifted.poly p i) y)
      (factor*S) := by
  rw [← sections.symm.hasSum_iff]
  have u := sections.symm.summable_iff.mpr
    ((straight.absolute h.summable).sub ((shifted.absolute h.summable).mul_left 2))
  have a : HasSum (fun x : ι → ℕ ↦ ∑' k,
      ((coefficient (straight.poly p i) ∘ sections.symm) (x,k) -
        2*(coefficient (shifted.poly p i) ∘ sections.symm) (x,k))) (factor*S) := by
    refine (h.mul_left factor).congr_fun ?_
    intro x
    simp_rw [Form.value,← mul_div_assoc,← sub_div]
    rw [tsum_div_const,show (∑' k, (straight.kernel (evalZ p x) k -
      2*shifted.kernel (evalZ p x) k)) = _ from (evaluate (evalZ p x)).tsum_eq,PolynomialGrid.weight]
    split_ifs with e
    · simp [damping,e,div_eq_mul_inv]
    · simp
  have t := u.tsum_prod.trans a.tsum_eq
  exact t ▸ u.hasSum

public theorem difference (h : HasSum (PolynomialGrid.weight p i) S) :
    (∑' y, coefficient (straight.poly p i) y) -
    2*(∑' y, coefficient (shifted.poly p i) y) = factor * S :=
  ((straight.absolute h.summable).hasSum.sub
    ((shifted.absolute h.summable).hasSum.mul_left 2)).unique (combined h)

end
end MandelbrotArea.PositiveZeta
