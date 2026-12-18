module

public import MandelbrotArea.CubicMajorant
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Monomials in the two binomial sums

Index a term by the exponent j of the quadratic contribution. The
linear contribution then has exponent n-h-2j. The bound is obtained
by evaluating the binomial sum at positive real arguments.
-/

open Filter Metric Function MeasureTheory Finset MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace ProductSeries

@[expose] public def term (x y : ℂ) (h n j : ℕ) : ℂ :=
  if h + 2*j ≤ n then
    ((n+(n-h-j)).choose (n-h-j) : ℂ) *
      ((n-h-j).choose j * x^(n-h-j-j) * y^j)
  else 0

variable {h n j : ℕ} {x y : ℂ}

public lemma term_zero (d : n < h + 2*j) : term x y h n j = 0 := by
  simp [term,not_le.mpr d]

public lemma reflect (x y : ℂ) (h n : ℕ) (l : h ≤ n) :
    ∑ j ∈ range (n-h+1), term x y h n j = part x y h n := by
  rw [part,ite_eq_left l,trinomial]
  conv_rhs => rw [← sum_range_reflect _ (n-h+1)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [Nat.add_sub_cancel,show n-h-(n-h-j)=j by omega]
  rw [term]
  split
  · rfl
  next hn => simp [Nat.choose_eq_zero_of_lt (by omega : n-h-j < j)]

public lemma sum_term (x y : ℂ) (h n : ℕ) :
    ∑ j ∈ range (n+1), term x y h n j = part x y h n := by
  by_cases t : h ≤ n
  · rw [← reflect _ _ _ _ t]
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    exact term_zero (by omega)
  · rw [part,ite_eq_right t]
    exact sum_eq_zero fun _ _ ↦ term_zero (by omega)

public lemma term_norm (x y : ℂ) (h n j : ℕ) :
    (‖term x y h n j‖:ℂ) = term ‖x‖ ‖y‖ h n j := by
  unfold term
  split
  · simp [norm_pow]
  · simp

public lemma norm_sum (x y : ℂ) (h n : ℕ) :
    ∑ j ∈ range (n+1), ‖term x y h n j‖ = ‖part (‖x‖:ℂ) (‖y‖:ℂ) h n‖ := by
  have e : (↑(∑ j ∈ range (n+1), ‖term x y h n j‖) : ℂ) =
      part (‖x‖:ℂ) (‖y‖:ℂ) h n := by
    rw [Complex.ofReal_sum]
    simp_rw [term_norm,sum_term]
  rw [← e,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

public lemma term_bound (e : Small x y) (h n j : ℕ) :
    ‖term x y h n j‖ ≤ 8/5 * 6^h * (4/15)^n := by
  by_cases d : j ≤ n
  · have p := single_le_sum (f := fun i ↦ ‖term x y h n i‖) (fun _ _ ↦ norm_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le d))
    rw [norm_sum] at p
    exact p.trans (e.abs.part_bound n h)
  · rw [term_zero (by omega),norm_zero]
    positivity

end ProductSeries

end
end MandelbrotArea.Three
