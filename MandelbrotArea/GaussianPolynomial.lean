module

public import MandelbrotArea.ImaginaryShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single polynomial in the right half-plane

Real and imaginary coefficients are stored as a pair of integer
polynomials. On the full nonnegative orthant the real part is at
least 2. On the lattice the series is dominated by the absolute
values of the real odd-kernel series.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.ShiftZeta
noncomputable section


open PolynomialGrid PositiveZeta

open MvPolynomial
variable {ι : Type} {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

/-- Gaussian integer coefficients given as real and imaginary parts. -/
public structure Gaussian (ι : Type) where
  R : MvPolynomial ι ℤ
  I : MvPolynomial ι ℤ

@[expose] public def Gaussian.value (q : Gaussian ι) (x : ι → ℕ) : ℂ :=
  ⟨evalZ q.R x,evalZ q.I x⟩

@[expose] public def Gaussian.Z (q : Gaussian ι) (s : ℂ) :=
  ∑' x : ι → ℕ, q.value x ^ (-s)

@[expose] public def Gaussian.term (q : Gaussian ι) (x : ι → ℕ) : ℂ := 1 / q.value x

public lemma Gaussian.at_one (q : Gaussian ι) : q.Z 1 = ∑' x, q.term x := by
  simp [Z,term,Complex.cpow_neg]

variable [Fintype ι]

@[expose] public def D (p : MvPolynomial ι ℤ) (i : ι) : MvPolynomial (Option ι) ℤ :=
  (X (some i)+1)*(1+(rename some p)^2 * ∏ j : ι, (X (some j)+1)^2)

@[expose] public def P (p : MvPolynomial ι ℤ) (i : ι) : Gaussian (Option ι) :=
  let y := 2*X none+1
  ⟨D p i * (2*y),D p i * (4*(rename some p)^2+1-y^2)⟩

public theorem orthant (p : MvPolynomial ι ℤ) (i : ι)
    (x : Option ι → ℝ) (v : ∀ j, 0 ≤ x j) : 2 ≤ aeval x (P p i).R := by
  simp only [P,D,map_mul,map_add,map_one,map_pow,map_ofNat,aeval_X,map_prod]
  have u : 1 ≤ 2*x none + 1 := by linarith [v none]
  refine (show (2:ℝ) ≤ 2*(2*x none+1) by linarith).trans
    (le_mul_of_one_le_left (by linarith) ?_)
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (v _))
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ sq_nonneg _))))

public theorem value (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) (k : ℕ) :
    (P p i).value (sections.symm (x,k)) =
      (damping p i x : ℂ) * shift (evalZ p x) (PositiveZeta.point k) := by
  have a (j : ι) : sections.symm (x,k) (some j) = x j := rfl
  have b : sections.symm (x,k) none = k := rfl
  apply Complex.ext <;> simp only [Gaussian.value,P,D,evalZ,map_mul,map_ofNat,map_add,map_one,map_pow,
    eval_X,map_sub,eval_rename,eval_prod,a,b,comp_def,damping,volumeFactor,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,shift,PositiveZeta.point] <;>
    push_cast <;> rfl

public theorem section_value (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) (k : ℕ) :
    ((P p i).term ∘ sections.symm) (x,k) = kernel (evalZ p x) k / damping p i x := by
  rw [comp_apply,Gaussian.term,value,kernel,div_div,mul_comm]

public lemma dominated (p : MvPolynomial ι ℤ) (i : ι) (v : Option ι → ℕ) :
    ‖(P p i).term v‖ ≤ ‖coefficient (denominatorPoly p i) v‖ := by
  obtain ⟨⟨x,k⟩,rfl⟩ := sections.symm.surjective v
  change ‖((P p i).term ∘ sections.symm) (x,k)‖ ≤ _
  rw [section_value,norm_div,Complex.norm_real,coefficient,
    denominator_eq,mul_comm,← div_div,norm_div]
  exact div_le_div_of_nonneg_right (bound _ _) (norm_nonneg _)

public theorem absolute (h : Summable (PolynomialGrid.weight p i)) : Summable (P p i).term :=
  (polynomial_sum _ _ h.hasSum).summable.norm.of_norm_bounded (dominated p i)

end
end MandelbrotArea.ShiftZeta
