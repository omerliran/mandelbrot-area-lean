module

public import MandelbrotArea.RadialSumLogCommonReciprocalSpeed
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
# Summable bounds for all fixed-denominator angular means
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

public theorem speed_sum (j : ℕ) (h : 0 < q) :
    HasSum (fun m ↦ aggregate j m (q*m) * (↑(q*m):ℂ)) (speed j q) :=
  total_weighted j h (endpoint_diff (formula_jet j h))

public theorem speed_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℕ, 0 < q →
      ‖speed j q‖ ≤ q * (3/4:ℝ)^q * B := by
  obtain ⟨B,t,a⟩ := aggregate_bound j
  let f := fun m : ℕ ↦ (m:ℝ) * (3/4:ℝ)^m
  have s : Summable f := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r:=(3/4:ℝ)) (by norm_num)
  have c : 0 ≤ ∑' m, f m := tsum_nonneg fun m ↦ by unfold f; positivity
  refine ⟨4/3 * B * ∑' m, f m,by positivity,fun q h ↦ ?_⟩
  have y (m : ℕ) : ‖aggregate j m (q*m) * (↑(q*m):ℂ)‖ ≤
      ((q:ℝ) * (3/4:ℝ)^q * (4/3 * B)) * f m := by
    cases m with
    | zero => simp [f]
    | succ m =>
      have u := a (m+1) (q*(m+1)) (dvd_mul_left _ _) (Nat.mul_pos h (Nat.succ_pos _))
      have e : (3/4:ℝ)^(q*(m+1)) ≤ (3/4:ℝ)^q * (3/4:ℝ)^m := by
        rw [← pow_add,Nat.mul_succ,add_comm _ q]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left m h) _)
      rw [norm_mul,Complex.norm_natCast,Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right
        (u.trans (mul_le_mul_of_nonneg_left e t)) (by positivity)).trans_eq ?_
      unfold f
      rw [pow_succ _ m]
      ring
  rw [← (speed_sum j h).tsum_eq]
  refine (norm_tsum_le_tsum_norm (speed_sum j h).summable.norm).trans
    (((speed_sum j h).summable.norm.tsum_le_tsum y (s.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left]
  ring

public theorem summable_speed (j : ℕ) :
    Summable (fun q : ℕ ↦ (q:ℂ) * speed j q) := by
  obtain ⟨B,t,a⟩ := speed_bound j
  refine Summable.of_norm_bounded ((summable_pow_mul_geometric_of_norm_lt_one 2
    (r:=(3/4:ℝ)) (by norm_num)).mul_right B) ?_
  intro q
  cases q with
  | zero => simp
  | succ q =>
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (a _ (Nat.succ_pos q))
      (Nat.cast_nonneg _)).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)

@[expose] public def signed (j q : ℕ) :=
  ∑ d ∈ q.divisors, mu (q/d) * (d * speed j d)

public lemma regroup (j q : ℕ) : signed j q = q * (j+1:ℂ) * incomingValue j q := by
  cases q with
  | zero => simp [signed]
  | succ q =>
    rw [signed,incomingValue,mul_div_cancel₀ _
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero q) (Post.Inverted.number j))]

public theorem balance (j n : ℕ) :
    ∑ q ∈ n.divisors, signed j q = n * speed j n := by
  cases n with
  | zero => simp
  | succ n =>
    apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=signed j)
      (g:=fun n ↦ (n:ℂ)*speed j n)).mpr _ _ (Nat.succ_pos n)
    intro m _
    rw [Nat.sum_divisorsAntidiagonal' (fun i l ↦ (ArithmeticFunction.moebius i:ℂ) *
      (l * speed j l))]
    rfl

@[expose] public def budget (j : ℕ) := ∑' n : ℕ, ‖(n:ℂ) * speed j n‖

public theorem signed_bound (j q : ℕ) : ‖signed j q‖ ≤ budget j := by
  rw [signed]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    ((summable_speed j).norm.sum_le_tsum q.divisors (fun _ _ ↦ norm_nonneg _)))
  intro d _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mu_le _)

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
