module

public import MandelbrotArea.CircleCorrelation
public import MandelbrotArea.RadialResolvent
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Hankel matrix of the positive-frequency responses

The first row of the square is explicit. Translating both indices by one
subtracts a single outer product. All matrix products below are ordinary
absolutely convergent series.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


/-- This positive number is the scale in the cubic matrix relation. -/
@[expose] public def scale : ℝ := total / 2

public lemma scale_pos : 0 < scale := half_pos total_pos

public lemma initial : sequence 0 = 1 := by rw [sequence,response]

public theorem correlation {k : ℕ} (p : 0 < k) :
    HasSum (fun i ↦ sequence i * sequence (i+k)) (scale * sequence k) := by
  have e : scale = π / (2 * (π-distribution.mass)) := by
    rw [scale,total,total_sum.tsum_eq,mass_exact]
    rw [div_div, mul_comm (2:ℝ)]
  rw [e]
  exact signal.correlation p

@[expose] public def hankel (i j : ℕ) : ℝ := sequence (i+j+1)
@[expose] public def square (i j : ℕ) : ℝ := ∑' m, hankel i m * hankel m j

public lemma hankel_symm (i j : ℕ) : hankel i j = hankel j i := by
  rw [hankel,hankel,add_comm i j]

public lemma square_symm (i j : ℕ) : square i j = square j i := by
  apply tsum_congr
  intro m
  rw [hankel_symm i,hankel_symm m j,mul_comm]

public lemma row_sum (i : ℕ) : Summable (fun m ↦ (hankel i m)^2) := by
  simpa only [hankel,add_comm i,add_assoc] using
    (summable_nat_add_iff (i+1)).mpr total_sum.summable

public lemma square_sum (i j : ℕ) :
    HasSum (fun m ↦ hankel i m * hankel m j) (square i j) := by
  have t : Summable (fun m ↦ (hankel m j)^2) := by
    simpa only [hankel_symm j] using row_sum j
  exact (product_sum (row_sum i) t).hasSum

public lemma square_zero : square 0 0 = 2*scale-1 := by
  have t := (hasSum_nat_add_iff' 1).mpr total_sum
  simp only [Finset.range_one,Finset.sum_singleton,initial,one_pow] at t
  rw [scale,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply HasSum.unique (square_sum 0 0)
  rw [total,total_sum.tsum_eq]
  simpa only [hankel,zero_add,add_zero,sq] using t

public lemma square_edge {i : ℕ} (p : 0 < i) : square 0 i = (scale-1) * sequence i := by
  have t := (hasSum_nat_add_iff' 1).mpr (correlation p)
  simp only [Finset.range_one,Finset.sum_singleton,initial,one_mul,zero_add] at t
  rw [sub_mul,one_mul]
  apply HasSum.unique (square_sum 0 i)
  exact t.congr_fun fun n ↦ by rw [hankel,hankel,zero_add,add_right_comm n i 1]

public lemma square_step (i j : ℕ) :
    square (i+1) (j+1) = square i j - sequence (i+1) * sequence (j+1) := by
  have t := (hasSum_nat_add_iff' 1).mpr (square_sum i j)
  simp only [Finset.range_one,Finset.sum_singleton,hankel,zero_add,add_zero] at t
  apply HasSum.unique (square_sum _ _)
  exact t.congr_fun fun m ↦ by simp only [hankel]; ring_nf

end
end MandelbrotArea.Periods.Resolvent
