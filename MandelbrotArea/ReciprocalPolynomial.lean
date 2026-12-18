module

public import MandelbrotArea.LatticeDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single reciprocal polynomial on the full lattice

Multiply the damping polynomial by the odd-shift denominator. The
result has no lattice zeros. Although signs matter, the complete
series converges absolutely, so the new coordinate may be summed first.
-/

open Filter Function OAI.SingleFold OAI.SingleFold.Compiler
open scoped Topology Real

namespace MandelbrotArea.PolynomialGrid
noncomputable section

open MvPolynomial OddKernel

variable {ι : Type}

@[expose] public def coefficient (q : MvPolynomial ι ℤ) (x : ι → ℕ) : ℝ :=
  1/(evalZ q x:ℝ)

variable [Fintype ι]

@[expose] public def denominatorPoly (p : MvPolynomial ι ℤ) (i : ι) :
    MvPolynomial (Option ι) ℤ :=
  let r := rename some p
  (X (some i) + 1) * (1 + r^2 * ∏ j : ι, (X (some j) + 1)^2) *
    ((2*X none + 1)^2 - 4*r^2)

@[expose] public def sections : ((Option ι) → ℕ) ≃ (ι → ℕ) × ℕ :=
  Equiv.piOptionEquivProd.trans (Equiv.prodComm _ _)

variable (p : MvPolynomial ι ℤ) (i : ι)

public theorem denominator_eq (x : ι → ℕ) (k : ℕ) :
    (evalZ (denominatorPoly p i) (sections.symm (x,k)):ℝ) =
      damping p i x * ((2*(k:ℝ)+1)^2 - 4*(evalZ p x:ℝ)^2) := by
  have a (j : ι) : sections.symm (x,k) (some j) = x j := rfl
  have b : sections.symm (x,k) none = k := rfl
  simp only [denominatorPoly,evalZ,map_mul,map_ofNat,map_add,map_one,map_pow,
    eval_X,map_sub,eval_rename,eval_prod,a,b,comp_def]
  push_cast
  rfl

public theorem regular (y : Option ι → ℕ) : evalZ (denominatorPoly p i) y ≠ 0 := by
  obtain ⟨⟨x,k⟩,rfl⟩ := sections.symm.surjective y
  have h := mul_ne_zero (damping_pos p i x).ne' (denominator (evalZ p x) k)
  rw [← denominator_eq] at h
  exact_mod_cast h

private lemma section_eq (x : ι → ℕ) (k : ℕ) :
    (coefficient (denominatorPoly p i) ∘ sections.symm) (x,k) =
      kernel (evalZ p x) k / damping p i x := by
  rw [comp_apply,coefficient,denominator_eq,kernel,div_div,mul_comm]

private lemma absolute (h : Summable (weight p i)) :
    Summable (coefficient (denominatorPoly p i) ∘ sections.symm) := by
  rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  constructor
  · intro x
    simp_rw [section_eq]
    exact ((evaluate _).summable.div_const _).norm
  · refine ((damping_sum h).mul_left (π^2/8)).of_nonneg_of_le
      (fun x ↦ tsum_nonneg fun k ↦ norm_nonneg _) ?_
    intro x
    simp_rw [section_eq,norm_div,Real.norm_eq_abs,abs_of_pos (damping_pos p i x)]
    rw [tsum_div_const,mul_one_div]
    exact div_le_div_of_nonneg_right (bound (evalZ p x)) (damping_pos p i x).le

public theorem polynomial_sum {S : ℝ} (h : HasSum (weight p i) S) :
    HasSum (coefficient (denominatorPoly p i)) (π^2/8*S) := by
  rw [← sections.symm.hasSum_iff]
  have s := absolute p i h.summable
  have a : HasSum (fun x : ι → ℕ ↦ ∑' k,
      (coefficient (denominatorPoly p i) ∘ sections.symm) (x,k)) (π^2/8*S) := by
    refine (h.mul_left (π^2/8)).congr_fun ?_
    intro x
    simp_rw [section_eq]
    rw [tsum_div_const,(evaluate _).tsum_eq,weight]
    split_ifs with e
    · simp [damping,e,div_eq_mul_inv]
    · simp
  have e := s.tsum_prod.trans a.tsum_eq
  exact e ▸ s.hasSum

end
end MandelbrotArea.PolynomialGrid
