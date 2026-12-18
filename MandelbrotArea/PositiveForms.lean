module

public import MandelbrotArea.RegularCancellation
public import MandelbrotArea.ReciprocalPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two positive polynomials

Each factor other than the grid denominator is one plus a square
or product of squares. Thus the polynomials are at least one on
the whole nonnegative real orthant.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open PolynomialGrid MvPolynomial

variable {ι : Type} [Fintype ι]


public inductive Form
  | straight
  | shifted

namespace Form

@[expose] public def poly (b : Form) (p : MvPolynomial ι ℤ) (i : ι) :
    MvPolynomial (Option ι) ℤ :=
  let r := rename some p
  let y := 2*X none + 1
  let z := 2*r
  (X (some i)+1) * (1 + r^2 * ∏ j : ι, (X (some j) + 1)^2) *
    match b with
    | .straight => (z^2+1)*(y^2+1)
    | .shifted => ((y-z)^2+1)*((y+z)^2+1)

@[expose] public def kernel : Form → ℤ → ℕ → ℝ
  | .straight => row
  | .shifted => cross

public lemma bound (b : Form) (t : ℤ) (k : ℕ) :
    0 ≤ b.kernel t k ∧ b.kernel t k ≤ even (point k) := by
  cases b
  · exact row_cost t k
  · exact cross_cost t k

public theorem orthant (b : Form) (p : MvPolynomial ι ℤ) (i : ι)
    (x : Option ι → ℝ) (m : ∀ j, 0 ≤ x j) : 1 ≤ aeval x (b.poly p i) := by
  simp only [poly,map_mul,map_add,map_one,map_pow,aeval_X,map_prod]
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (m _))
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _))))) ?_
  cases b <;> simp only [map_mul,map_pow,map_add,map_one] <;>
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_left (sq_nonneg _))

public lemma lattice (b : Form) (p : MvPolynomial ι ℤ) (i : ι) (x : Option ι → ℕ) :
    1 ≤ evalZ (b.poly p i) x := by
  simp only [poly,evalZ,map_mul,map_add,map_one,map_pow,eval_X,eval_prod]
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _))))) ?_
  cases b <;> simp only [map_mul,map_pow,map_add,map_one] <;>
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_left (sq_nonneg _))

public theorem value (b : Form) (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) (k : ℕ) :
    (coefficient (b.poly p i) ∘ sections.symm) (x,k) =
    b.kernel (evalZ p x) k / damping p i x := by
  have a (j : ι) : sections.symm (x,k) (some j) = x j := rfl
  have d : sections.symm (x,k) none = k := rfl
  cases b <;> simp only [comp_apply,coefficient,kernel,row,cross,point,poly,evalZ,
    map_mul,map_ofNat,map_add,map_one,map_pow,eval_X,map_sub,eval_rename,eval_prod,
    a,d,comp_def,damping,volumeFactor] <;> push_cast <;> rw [div_div,mul_comm]

end Form

end
end MandelbrotArea.PositiveZeta
