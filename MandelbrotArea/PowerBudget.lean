module

public import MandelbrotArea.PowerRepeat
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summing the discarded exact periods, before combining repetitions

For a return of length q, all pairs (m,k) with q not dividing m
have absolutely summable inverse multiplier sums with weight 1/(mk).
The absolute value is taken separately for each exact period and power.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

public theorem repeats_summable (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ repeats c q n / n) := by
  have d := cost_off s v
  refine summable_of_sum_range_le (fun i ↦ div_nonneg (repeats_nn _ _ _) (by positivity))
    (c:=∑' m : ℕ, if q ∣ m then 0 else costRow c m / m) ?_
  intro n
  have h (i) (w : i ∈ Finset.range n) :
      repeats c q i / i = ∑ m ∈ Finset.range n,
        if q ∣ m then 0 else if m ∈ i.properDivisors then ‖exactPower m (i/m) c‖ / (i:ℝ)
          else 0 := by
    have r : i.properDivisors ⊆ Finset.range n := by
      intro m l
      exact Finset.mem_range.mpr
        ((Nat.mem_properDivisors.mp l).2.trans (Finset.mem_range.mp w))
    rw [repeats,Finset.sum_div,Finset.sum_filter]
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset r ?_)
    · intro m l
      simp only [ite_eq_left l]
      by_cases a : q ∣ m <;> simp [a]
    intro m _ b
    simp [b]
  rw [Finset.sum_congr rfl h,Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) (d.sum_le_tsum (Finset.range n) ?_)
  · intro m _
    by_cases g : q ∣ m
    · simp [g]
    simp only [ite_eq_right g,← Finset.sum_filter]
    exact proper_sum (repelling s) _ _
  intro m _
  split_ifs
  · exact le_rfl
  exact div_nonneg (cost_nonnegative _ _) (by positivity)

@[expose] public def discarded (c : ℂ) (q n : ℕ) :=
  ∑ m ∈ n.divisors.filter (fun i ↦ ¬ q ∣ i), ‖exactPower m (n/m) c‖

public lemma discarded_nn (c : ℂ) (q n : ℕ) : 0 ≤ discarded c q n :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

public lemma sum_exact (s : Repelling c) (p : 0 < n) :
    trace n c = ∑ m ∈ n.divisors, exactPower m (n/m) c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [← power_one s,decompose_power p,mul_one]

public lemma discarded_bound (s : Repelling c) (p : 0 < n) (q : ℕ) :
    discarded c q n ≤ (if q ∣ n then 0 else ‖trace n c‖) + 2 * repeats c q n := by
  by_cases b : q ∣ n
  · have l : n.divisors.filter (fun i ↦ ¬ q ∣ i) =
        n.properDivisors.filter (fun i ↦ ¬ q ∣ i) := by
      rw [← Nat.insert_self_properDivisors p.ne',Finset.filter_insert]
      simp [b]
    rw [ite_eq_left b,zero_add,discarded,l]
    exact le_mul_of_one_le_left (repeats_nn c q n) (by norm_num)
  have e (m) (d : m ∈ n.divisors) : ¬ q ∣ m :=
    fun t ↦ b (t.trans (Nat.dvd_of_mem_divisors d))
  have t : repeats c q n = ∑ m ∈ n.properDivisors, ‖exactPower m (n/m) c‖ := by
    rw [repeats,Finset.filter_true_of_mem (fun i l ↦ e i (Nat.properDivisors_subset_divisors l))]
  have h := sum_exact s p
  rw [← Nat.insert_self_properDivisors p.ne',Finset.sum_insert Nat.self_notMem_properDivisors] at h
  have u := norm_sub_le (trace n c) (∑ i ∈ n.properDivisors, exactPower i (n/i) c)
  rw [sub_eq_of_eq_add h] at u
  rw [discarded,Finset.filter_true_of_mem e,← Nat.insert_self_properDivisors p.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors,ite_eq_right b,t]
  linarith only [u,norm_sum_le n.properDivisors (fun i ↦ exactPower i (n/i) c)]

public theorem discarded_summable (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ discarded c q n / n) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((off_multiples s v).add ((repeats_summable s v).mul_left 2)) ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have t := div_le_div_of_nonneg_right (discarded_bound (repelling s) p q)
    (Nat.cast_nonneg (α:=ℝ) n)
  rw [Real.norm_of_nonneg (div_nonneg (discarded_nn _ _ _) (by positivity))]
  simpa only [add_div,ite_div,zero_div,mul_div_assoc] using t

end
end MandelbrotArea.Periods.Susceptibility
