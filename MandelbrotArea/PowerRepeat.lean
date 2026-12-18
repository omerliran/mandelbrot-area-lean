module

public import MandelbrotArea.PowerExact
public import MandelbrotArea.PeriodicCenters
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
# A budget for all higher powers of the inverse multipliers

At a repelling cycle we can sum the absolute values from exponent
two on. For periods not divisible by a given return time this budget
is summable after normalization by the period.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

public lemma repeated_powers (h : 1 < ‖w‖) (I : Finset ℕ) :
    (∑ k ∈ I, ‖w⁻¹ ^ (k+2)‖) ≤ ((‖w‖-1)⁻¹)^2 := by
  have t := zero_lt_one.trans h
  have a : 0 ≤ ‖w‖⁻¹ := by positivity
  have p := inv_lt_one_of_one_lt₀ h
  have u := (summable_geometric_of_lt_one a p).sum_le_tsum I (fun _ _ ↦ by positivity)
  rw [tsum_geometric_of_lt_one a p] at u
  simp_rw [norm_pow,norm_inv,pow_add,← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right u (sq_nonneg _)).trans ?_
  have y : 1-‖w‖⁻¹ = (‖w‖-1) / ‖w‖ := by field_simp
  rw [y,inv_div]
  have b := sub_pos.mpr h
  field_simp
  linarith

public lemma exact_powers_bound (s : Repelling c) (p : 0 < m) (I : Finset ℕ) :
    (∑ k ∈ I, ‖exactPower m (k+2) c‖) ≤ costRow c m := by
  refine (Finset.sum_le_sum (s:=I) (fun k _ ↦
    norm_sum_le (exactPoints c m) (fun z ↦ (mulAt c z m)⁻¹^(k+2)))).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ h ↦ repeated_powers (repels s p (exact_fixed h)) I

public lemma cost_nonnegative (c : ℂ) (m : ℕ) : 0 ≤ costRow c m :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public theorem cost_off (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ if q ∣ n then 0 else costRow c n / n) := by
  have b := mass_off_multiples s v
  refine Summable.of_norm_bounded_eventually_nat (b.mul_left 4) ?_
  filter_upwards [eventually_gt_atTop 0,b.tendsto_atTop_zero.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)] with n p h
  split_ifs at h ⊢ with a
  · simp
  have l : 0 < (n:ℝ) := by exact_mod_cast p
  rw [Real.norm_of_nonneg (div_nonneg (cost_nonnegative _ _) l.le),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fast_row (repelling s) p
    (by linarith only [(div_lt_iff₀ l).mp h])) l.le

@[expose] public def repeats (c : ℂ) (q n : ℕ) :=
  ∑ m ∈ n.properDivisors.filter (fun i ↦ ¬ q ∣ i), ‖exactPower m (n/m) c‖

public lemma repeats_nn (c : ℂ) (q n : ℕ) : 0 ≤ repeats c q n :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

public lemma proper_power (t : m ∈ n.properDivisors) : 2 ≤ n/m := by
  obtain ⟨h,b⟩ := Nat.mem_properDivisors.mp t
  have e := Nat.mul_div_cancel' h
  by_contra! v
  have l := Nat.mul_le_mul_left m (show n/m ≤ 1 by omega)
  omega

public lemma proper_sum (s : Repelling c) (m n : ℕ) :
    (∑ i ∈ (Finset.range n).filter (fun i ↦ m ∈ i.properDivisors),
      ‖exactPower m (i/m) c‖ / (i:ℝ)) ≤ costRow c m / m := by
  let I := (Finset.range n).filter (fun i ↦ m ∈ i.properDivisors)
  rcases I.eq_empty_or_nonempty with h|⟨j,h⟩
  · unfold I at h
    rw [h,Finset.sum_empty]
    exact div_nonneg (cost_nonnegative _ _) (by positivity)
  have p := divisor_pos (Nat.properDivisors_subset_divisors (Finset.mem_filter.mp h).2)
  let g := fun i : ℕ ↦ i/m-2
  have u (i) (v : i ∈ I) : g i + 2 = i/m := Nat.sub_add_cancel
    (proper_power (Finset.mem_filter.mp v).2)
  have e (i) (v : i ∈ I) : m*(g i+2) = i := by
    rw [u _ v,Nat.mul_div_cancel' (Nat.mem_properDivisors.mp (Finset.mem_filter.mp v).2).1]
  have y : InjOn g I := by
    intro a l b t w
    exact (e _ l).symm.trans (by rw [w,e _ t])
  have r := exact_powers_bound s p (I.image g)
  rw [Finset.sum_image y] at r
  refine le_trans ?_ (div_le_div_of_nonneg_right r (by positivity))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i v
  rw [u _ v]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast p)
    (by exact_mod_cast (Nat.mem_properDivisors.mp (Finset.mem_filter.mp v).2).2.le)

end
end MandelbrotArea.Periods.Susceptibility
