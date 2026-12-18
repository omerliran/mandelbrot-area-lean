module

public import MandelbrotArea.LatticeWeights
public import MandelbrotArea.OddKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Controlling the mass away from the zero set

The damping polynomial takes value one on the chosen lattice sites.
Off them it dominates the product of all squared, incremented lattice
coordinates. The reciprocal product has a convergent sum in every
finite dimension.
-/

open Filter Function OAI.SingleFold OAI.SingleFold.Compiler
open scoped Topology Real

namespace MandelbrotArea.PolynomialGrid
noncomputable section

open MvPolynomial

variable {ι : Type} [Fintype ι]

@[expose] public def volumeFactor (x : ι → ℕ) : ℝ := ∏ i, ((x i:ℝ)+1)^2

public lemma volumeFactor_pos (x : ι → ℕ) : 0 < volumeFactor x :=
  Finset.prod_pos fun i _ ↦ by positivity

public theorem reciprocal (ι : Type) [hι : Fintype ι] :
    Summable (fun x : ι → ℕ ↦ 1 / volumeFactor x) := by
  refine Fintype.induction_empty_option (P := fun α [Fintype α] ↦
    Summable (fun x : α → ℕ ↦ 1 / volumeFactor x)) ?_ ?_ ?_ ι
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).summable_iff]
    refine h.congr ?_
    intro x
    simp only [comp_apply,volumeFactor]
    congr 1
    exact Fintype.prod_equiv e _ _ fun i ↦ by simp
  · exact (hasSum_fintype _).summable
  · intro α _ a
    let e : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
    rw [← e.symm.summable_iff]
    have o : Summable (fun k : ℕ ↦ 1 / ((k:ℝ)+1)^2) := by
      simpa using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    refine (o.mul_of_nonneg a (fun i ↦ by change 0 ≤ _; positivity)
      (fun i ↦ one_div_nonneg.mpr (volumeFactor_pos i).le)).congr ?_
    intro x
    rw [comp_apply,volumeFactor,volumeFactor,Fintype.prod_option,one_div_mul_one_div]
    rfl

@[expose] public def damping (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) : ℝ :=
  ((x i:ℝ)+1) * (1+(evalZ p x:ℝ)^2 * volumeFactor x)

public lemma damping_pos (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    0 < damping p i x := by
  have := volumeFactor_pos x
  unfold damping
  positivity

public lemma damping_bound (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) :
    1 / damping p i x ≤ weight p i x + 1 / volumeFactor x := by
  have v := volumeFactor_pos x
  unfold weight damping
  split_ifs with e
  · simpa [e] using (one_div_nonneg.mpr v.le)
  · have a : 1 ≤ (evalZ p x)^2 := by
      have := sq_pos_of_ne_zero e
      omega
    have b : 1 ≤ (evalZ p x:ℝ)^2 := by exact_mod_cast a
    rw [zero_add]
    apply one_div_le_one_div_of_le v
    calc
      _ ≤ (evalZ p x:ℝ)^2 * volumeFactor x := le_mul_of_one_le_left v.le b
      _ ≤ 1 + (evalZ p x:ℝ)^2 * volumeFactor x := le_add_of_nonneg_left zero_le_one
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by simp)

public lemma damping_sum {p : MvPolynomial ι ℤ} {i : ι} (h : Summable (weight p i)) :
    Summable (fun x ↦ 1 / damping p i x) :=
  (h.add (reciprocal ι)).of_nonneg_of_le
    (fun x ↦ one_div_nonneg.mpr (damping_pos p i x).le)
    (damping_bound p i)

end
end MandelbrotArea.PolynomialGrid
