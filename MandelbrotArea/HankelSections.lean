module

public import MandelbrotArea.HankelDefect
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounds for the finite principal sections

The full output energy of every finitely supported input is its quadratic
form against the square. One constant therefore works at every size.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


@[expose] public def output (x : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x i * hankel i m

public theorem output_sum (x : ℕ → ℝ) (n : ℕ) :
    HasSum (fun m ↦ output x n m ^ 2) (form square x n) := by
  let b := fun (i j m : ℕ) ↦ x i * x j * (hankel i m * hankel m j)
  have t (i : ℕ) : HasSum (fun m ↦ ∑ j ∈ Finset.range n, b i j m)
      (∑ j ∈ Finset.range n, x i * x j * square i j) :=
    hasSum_sum (f := b i) fun j _ ↦ (square_sum i j).mul_left _
  apply (hasSum_sum (s := Finset.range n) (fun i _ ↦ t i)).congr_fun
  intro m
  rw [output,sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hankel_symm j m]
  unfold b
  ring

/-- A candidate upper bound for all finite principal section norms.
No infinite sum occurs in this predicate. -/
@[expose] public def Controls (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ (x : ℕ → ℝ) (n : ℕ),
    (∑ m ∈ Finset.range n, output x n m ^ 2) ≤ t^2 * ∑ i ∈ Finset.range n, (x i)^2

public theorem controls : Controls scale := by
  refine ⟨scale_pos.le,fun x n ↦ ?_⟩
  apply le_trans _ (square_bound x n)
  rw [← (output_sum x n).tsum_eq]
  exact (output_sum x n).summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

/-- All products in the eigenvalue equation are required to converge. -/
@[expose] public def Eigen (t : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, (∃ i, x i ≠ 0) ∧ Summable (fun i ↦ x i ^ 2) ∧
    ∀ j, HasSum (fun i ↦ x i * hankel i j) (t * x j)

public theorem Controls.eigen_bound {s t : ℝ} (c : Controls s) (e : Eigen t) : |t| ≤ s := by
  obtain ⟨x,⟨i,h⟩,b,r⟩ := e
  let u := ∑' i, x i ^ 2
  have p : 0 < u := (sq_pos_of_ne_zero h).trans_le (b.le_tsum i (fun _ _ ↦ sq_nonneg _))
  have q (k : ℕ) : (∑ j ∈ Finset.range k, (t * x j)^2) ≤ s^2 * u := by
    have l : Tendsto (fun n ↦ ∑ j ∈ Finset.range k, output x n j ^ 2) atTop
        (𝓝 (∑ j ∈ Finset.range k, (t * x j)^2)) :=
      tendsto_finsetSum _ fun j _ ↦ (r j).tendsto_sum_nat.pow 2
    apply le_of_tendsto l
    filter_upwards [eventually_ge_atTop k] with n nk
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono nk)
      (fun _ _ _ ↦ sq_nonneg _))
    exact (c.2 x n).trans (mul_le_mul_of_nonneg_left
      (b.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
  have a : t^2 * u ≤ s^2 * u := by
    apply le_of_tendsto (b.hasSum.tendsto_sum_nat.const_mul (t^2))
    exact Eventually.of_forall fun k ↦ by simpa only [mul_pow,Finset.mul_sum] using q k
  apply le_of_sq_le_sq _ c.1
  rw [sq_abs]
  exact le_of_mul_le_mul_right a p

end
end MandelbrotArea.Periods.Resolvent
