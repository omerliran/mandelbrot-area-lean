module

public import MandelbrotArea.RadialTaylor
public import MandelbrotArea.HankelSquare
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The normalized resolvent as an analytic power series

The product calculation also proves that the denominator does not vanish
anywhere in the open unit disk.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


variable {z : ℂ}

@[expose] public def sumAt (z : ℂ) : ℂ := ∑' i, (sequence i:ℂ) * z^i

public lemma sumAt_hasSum (b : ‖z‖ < 1) :
    HasSum (fun i ↦ (sequence i:ℂ) * z^i) (sumAt z) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) b).mul_left
    (1+total))
  intro i
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (sequence i)^2 ≤ total := total_sum.summable.le_tsum i (fun _ _ ↦ sq_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (sequence i-1),sq_nonneg (sequence i+1)]

@[expose] public def denominator (z : ℂ) (n : ℕ) :=
  (if n = 0 then (π:ℂ) else 0) - (table n:ℂ) * z^n

public lemma denominator_sum (b : ‖z‖ < 1) :
    HasSum (denominator z) ((π:ℂ)-B z) :=
  (hasSum_ite_eq (0:ℕ) (π:ℂ)).sub (B_series b)

public lemma convolve (z : ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (sequence i:ℂ)*z^i*denominator z (n-i)) =
      if n = 0 then (π:ℂ) else 0 := by
  rcases n.eq_zero_or_pos with rfl|p
  · simp [denominator,table_zero,initial]
  rw [Finset.sum_range_succ,ite_eq_right p.ne',Nat.sub_self,
    show denominator z 0 = π by simp [denominator,table_zero]]
  have t : (∑ i ∈ Finset.range n, (sequence i:ℂ)*z^i*denominator z (n-i)) =
      -((∑ i ∈ Finset.range n, table (n-i) * sequence i:ℝ):ℂ) * z^n := by
    rw [Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i l
    have o := Finset.mem_range.mp l
    rw [denominator,ite_eq_right (by omega),Complex.ofReal_mul,
      show z^n = z^i*z^(n-i) from by rw [← pow_add,Nat.add_sub_of_le o.le]]
    ring
  have e : (∑ i ∈ Finset.range n, table (n-i) * sequence i) = sequence n * π := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [sequence,response_step,div_mul_cancel₀ _ Real.pi_pos.ne']
    rfl
  rw [t,e,Complex.ofReal_mul]
  ring

public theorem resolvent_product (b : ‖z‖ < 1) : sumAt z * ((π:ℂ) - B z) = π := by
  have t := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (sumAt_hasSum b).summable.norm (denominator_sum b).summable.norm
  rw [(sumAt_hasSum b).tsum_eq,(denominator_sum b).tsum_eq] at t
  simp_rw [convolve] at t
  simpa using t

public theorem resolvent_series (b : ‖z‖ < 1) :
    HasSum (fun i ↦ (sequence i:ℂ) * z^i) ((π:ℂ)/(π-B z)) := by
  have e := resolvent_product b
  have p := right_ne_zero_of_mul (e.trans_ne (by exact_mod_cast Real.pi_pos.ne'))
  rw [← (eq_div_iff p).mpr e]
  exact sumAt_hasSum b

end
end MandelbrotArea.Periods.Resolvent
