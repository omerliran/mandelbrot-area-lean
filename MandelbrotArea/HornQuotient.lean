module

public import MandelbrotArea.ReciprocalPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Horn series with reciprocal-polynomial coefficients

We use the rational-shift-quotient definition of a Horn series. Here all
coefficients are nonzero and every shift quotient is the quotient of two
integer polynomials with no lattice poles. No holonomicity is asserted.
The argument of interest is the all-ones corner of the polydisk.
-/

open Filter Function OAI.SingleFold OAI.SingleFold.Compiler
open scoped Topology Real

namespace MandelbrotArea.PolynomialGrid
noncomputable section

open MvPolynomial

variable {ι : Type}

/-- Increment just one index. -/
@[expose] public def increment (i : ι) (x : ι → ℕ) : ι → ℕ := by
  classical
  exact fun j ↦ x j + if i=j then 1 else 0

@[expose] public def translate (i : ι) (q : MvPolynomial ι ℤ) : MvPolynomial ι ℤ := by
  classical
  exact bind₁ (fun j ↦ X j + if i=j then 1 else 0) q

public lemma translate_eval (i : ι) (q : MvPolynomial ι ℤ) (x : ι → ℕ) :
    evalZ (translate i q) x = evalZ q (increment i x) := by
  classical
  unfold evalZ translate
  rw [← aeval_eq_eval,aeval_bind₁]
  simp only [aeval_eq_eval]
  apply congrArg (fun g ↦ MvPolynomial.eval g q)
  funext j
  by_cases e : i=j <;> simp [increment,e]

/-- Coefficientwise rational quotient criterion in each coordinate. -/
@[expose] public def Horn (a : (ι → ℕ) → ℝ) : Prop :=
  (∀ x, a x ≠ 0) ∧ ∀ i : ι, ∃ p q : MvPolynomial ι ℤ,
    (∀ x, evalZ q x ≠ 0) ∧ ∀ x, a (increment i x) / a x =
      (evalZ p x:ℝ) / (evalZ q x:ℝ)

public lemma isHorn {q : MvPolynomial ι ℤ} (h : ∀ x, evalZ q x ≠ 0) :
    Horn (coefficient q) := by
  refine ⟨fun x ↦ one_div_ne_zero (by exact_mod_cast h x),fun i ↦
    ⟨q,translate i q,fun x ↦ by rw [translate_eval]; exact h _,?_⟩⟩
  intro x
  simp [coefficient,translate_eval,div_eq_mul_inv,mul_comm]

variable [Fintype ι]

@[expose] public def term (q : MvPolynomial ι ℤ) (z : ι → ℂ) (x : ι → ℕ) : ℂ :=
  (coefficient q x:ℂ) * ∏ i, z i ^ x i

/-- The series is used only where it converges absolutely. -/
@[expose] public def H (q : MvPolynomial ι ℤ) (z : ι → ℂ) : ℂ := ∑' x, term q z x

public theorem polydisk {q : MvPolynomial ι ℤ} (h : Summable (coefficient q))
    {z : ι → ℂ} (l : ∀ i, ‖z i‖ ≤ 1) : Summable (fun x ↦ ‖term q z x‖) := by
  apply h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro x
  rw [term,norm_mul,Complex.norm_real,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun i _ ↦ norm_nonneg _) (fun i _ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (l i)))

@[simp] public theorem H_one (q : MvPolynomial ι ℤ) :
    H q 1 = ((∑' x, coefficient q x : ℝ) : ℂ) := by
  simp [H,term,Complex.ofReal_tsum]

/-- A finite integer polynomial with the promised regularity. -/
public structure Regular (q : MvPolynomial ι ℤ) : Prop where
  nonzero : ∀ y, evalZ q y ≠ 0
  horn : Horn (coefficient q)
  absolute : Summable (coefficient q)
  convergence : ∀ z, (∀ i, ‖z i‖ ≤ 1) → Summable (fun x ↦ ‖term q z x‖)

@[expose] public def corner (q : MvPolynomial ι ℤ) : ℝ :=
  8 / π^2 * (H q 1).re

public theorem corner_eq {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}
    (h : HasSum (weight p i) S) :
    Regular (denominatorPoly p i) ∧ corner (denominatorPoly p i) = S := by
  have s := polynomial_sum p i h
  refine ⟨⟨regular p i,isHorn (regular p i),s.summable,fun _ ↦ polydisk s.summable⟩,?_⟩
  rw [corner,H_one,Complex.ofReal_re,s.tsum_eq]
  field_simp

end
end MandelbrotArea.PolynomialGrid
