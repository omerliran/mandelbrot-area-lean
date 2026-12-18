module

public import MandelbrotArea.RadialSumChebyshevResolution
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Exponential cancellation in the full exterior resolvent at modulus two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

public lemma full_bound (h : Fast c) (t : 0 < n) (u : 0 < q) :
    ‖powerTrace n q c‖ ≤ 2*(3/4:ℝ)^n := by
  have s := h.repelling
  have b : 2 ≤ (2:ℝ)^n := le_self_pow₀ (by norm_num) t.ne'
  have a : 0 < (2:ℝ)^n := by positivity
  have v : ((2:ℝ)^n)⁻¹ ≤ (3/4:ℝ)^n := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rcases eq_or_ne q 1 with rfl|e
  · have f : powerTrace n 1 c =
        -∑ z ∈ fixed c n, (mulAt c z n*(mulAt c z n-1))⁻¹ := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
      exact (power_one s n).trans (weighted_trace s n)
    rw [f,norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ fixed c n, ((2:ℝ)^n*((2:ℝ)^n/2))⁻¹ := by
        refine Finset.sum_le_sum fun z d ↦ ?_
        rw [norm_inv,norm_mul]
        have i := h _ t z d
        have y := norm_sub_norm_le (mulAt c z n) 1
        rw [norm_one] at y
        exact inv_anti₀ (by positivity)
          (mul_le_mul i (by linarith) (by positivity) (norm_nonneg _))
      _ = 2 * ((2:ℝ)^n)⁻¹ := by
        rw [Finset.sum_const,nsmul_eq_mul,fixed_card s t]
        push_cast
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left v (by norm_num)
  refine (power_bound t a (h n t) q).trans ?_
  have p : (((2:ℝ)^n)⁻¹)^q ≤ (((2:ℝ)^n)⁻¹)^2 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by omega)
  exact (mul_le_mul_of_nonneg_left p a.le).trans ((le_of_eq (show
    (2:ℝ)^n * (((2:ℝ)^n)⁻¹)^2 = ((2:ℝ)^n)⁻¹ by field_simp)).trans
      (v.trans (by linarith [show 0 ≤ (3/4:ℝ)^n by positivity])))

public lemma exact_bound (h : Fast c) (t : 0 < p) (k : ℕ) :
    ‖exactPower p k c‖ ≤ 2^p * ((2:ℝ)^p)⁻¹^k := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ exactPoints c p, ((2:ℝ)^p)⁻¹^k := by
      apply Finset.sum_le_sum
      intro z l
      rw [norm_pow,norm_inv]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity) (h _ t _ (exact_fixed l))) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have d : (exactPoints c p).card ≤ 2^p :=
        (Finset.card_le_card (show exactPoints c p ⊆ fixed c p from
          fun _ e ↦ exact_fixed e)).trans (card_max c t)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) (by positivity)

public lemma repeated (h : Fast c) (u : 0 < q) (d : p ∈ n.properDivisors) :
    ‖exactPower p (n*q/p) c‖ ≤ (3/4:ℝ)^n := by
  obtain ⟨t,b⟩ := Means.proper d
  have v := dvd_mul_of_dvd_left (Nat.mem_properDivisors.mp d).1 q
  refine (exact_bound h t _).trans ?_
  rw [inv_pow,← pow_mul,Nat.mul_div_cancel' v]
  have y : (2:ℝ)^p ≤ (3/2:ℝ)^n := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) b)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have r : ((2:ℝ)^(n*q))⁻¹ ≤ ((2:ℝ)⁻¹)^n := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ u))
  exact (mul_le_mul y r (by positivity) (by positivity)).trans_eq
    (by rw [← mul_pow]; norm_num)

public lemma divisor_bound (h : Fast c) (u : 0 < q) (n : ℕ) :
    (∑ p ∈ n.divisors, ‖exactPower p (n*q/p) c‖) ≤
      2*(n+1:ℝ)*(3/4:ℝ)^n := by
  rcases n with _|n
  · simp
  have t := Nat.succ_pos n
  have d := Nat.cons_self_properDivisors t.ne'
  have a := decompose_power t c q
  rw [← d,Finset.sum_cons] at a ⊢
  have y : ((n+1).properDivisors.card:ℝ) ≤ ((n+1:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    refine Nat.le_trans ?_ (Nat.card_divisors_le_self _)
    rw [← d,Finset.card_cons]
    exact Nat.le_succ _
  have v : (∑ p ∈ (n+1).properDivisors, ‖exactPower p ((n+1)*q/p) c‖) ≤
      ((n+1:ℕ):ℝ) * (3/4:ℝ)^(n+1) := by
    refine (Finset.sum_le_sum (fun _ e ↦ repeated h u e)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right y (by positivity)
  have i := (norm_sum_le (n+1).properDivisors (fun p ↦ exactPower p ((n+1)*q/p) c)).trans v
  rw [eq_sub_of_add_eq a.symm]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add (full_bound h t u) i)) v).trans_eq
    (by simp only [Nat.succ_eq_add_one]; ring)

@[expose] public def cell (c : ℂ) (q n p : ℕ) :=
  if p ∈ n.divisors then exactPower p (n*q/p) c else 0

public lemma cell_sum (c : ℂ) (q n : ℕ) :
    HasSum (cell c q n) (if n = 0 then 0 else powerTrace n q c) := by
  rcases n with _|n
  · rw [ite_eq_left rfl]; exact hasSum_zero.congr_fun fun n ↦ by simp [cell]
  rw [ite_eq_right (Nat.succ_ne_zero n),decompose_power (Nat.succ_pos n)]
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (f:=cell c q (n+1)) (s:=(n+1).divisors) (fun _ e ↦ ite_eq_right e) using 1
  exact Finset.sum_congr rfl fun _ e ↦ (ite_eq_left e).symm

public lemma abs_sum (c : ℂ) (q n : ℕ) :
    HasSum (fun p ↦ ‖cell c q n p‖) (∑ p ∈ n.divisors, ‖exactPower p (n*q/p) c‖) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (f:=fun p ↦ ‖cell c q n p‖) (s:=n.divisors)
      (fun _ e ↦ by rw [cell,ite_eq_right e,norm_zero]) using 1
  exact Finset.sum_congr rfl fun _ e ↦ by rw [cell,ite_eq_left e]

public theorem absolute (h : Fast c) (u : 0 < q) : Summable (uncurry (cell c q)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  have s := (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(3/4:ℝ)) (by norm_num)).add
    (summable_geometric_of_lt_one (r:=(3/4:ℝ)) (by norm_num) (by norm_num))
  refine ⟨fun n ↦ (abs_sum c q n).summable, Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) ?_ (s.mul_left 2)⟩
  intro n
  change (∑' p, ‖cell c q n p‖) ≤ _
  rw [(abs_sum c q n).tsum_eq]
  exact (divisor_bound h u n).trans_eq (by ring)

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
