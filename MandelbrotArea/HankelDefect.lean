module

public import MandelbrotArea.HankelCube
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of the defect on finite test vectors

The defect of the squared matrix is the Gram matrix of a triangular
array. Eliminate the first coordinate by subtracting an outer product.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


@[expose] public def pivot (i : ℕ) : ℝ := if i = 0 then 1-scale else sequence i
@[expose] public def defect (i j : ℕ) : ℝ := (if i = j then scale^2 else 0) - square i j
@[expose] public def reduced (i j : ℕ) : ℝ := defect i j - pivot i * pivot j

public lemma reduced_zero (j : ℕ) : reduced 0 j = 0 := by
  cases j with
  | zero => simp only [reduced,defect,pivot,↓reduceIte,square_zero]; ring
  | succ j =>
    simp only [reduced,defect,pivot,Nat.zero_ne_add_one,Nat.succ_ne_zero,↓reduceIte,
      square_edge (Nat.succ_pos j)]
    ring

public lemma reduced_right (i : ℕ) : reduced i 0 = 0 := by
  rw [reduced,defect,square_symm,mul_comm]
  simp only [eq_comm (a:=i)]
  exact reduced_zero i

public lemma reduced_succ (i j : ℕ) : reduced (i+1) (j+1) = defect i j := by
  simp only [reduced,defect,pivot,Nat.succ_ne_zero,↓reduceIte,Nat.succ.injEq,square_step]
  ring

@[expose] public def form (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * A i j

public lemma defect_step (x : ℕ → ℝ) (n : ℕ) :
    form defect x n = form reduced x n + (∑ i ∈ Finset.range n, x i * pivot i)^2 := by
  rw [form,form,sq,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [reduced]
  ring

public lemma eliminate (x : ℕ → ℝ) (n : ℕ) :
    form reduced x (n+1) = form defect (fun i ↦ x (i+1)) n := by
  simp only [form,Finset.sum_range_succ',reduced_zero,reduced_right,reduced_succ,
    mul_zero,Finset.sum_const_zero,add_zero]

public theorem defect_positive (x : ℕ → ℝ) (n : ℕ) : 0 ≤ form defect x n := by
  induction n generalizing x with
  | zero => simp [form]
  | succ n ih =>
    rw [defect_step,eliminate]
    exact add_nonneg (ih _) (sq_nonneg _)

public theorem square_bound (x : ℕ → ℝ) (n : ℕ) :
    form square x n ≤ scale^2 * ∑ i ∈ Finset.range n, (x i)^2 := by
  apply sub_nonneg.mp
  convert defect_positive x n using 1
  rw [form,form,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [defect,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,
    ite_eq_left hi]
  ring

end
end MandelbrotArea.Periods.Resolvent
