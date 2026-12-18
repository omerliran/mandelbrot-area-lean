module

public import MandelbrotArea.RadialSumPairSlope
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
# A binomial growth bound preserving selected small weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

variable {A B d t : ℝ}

@[expose] public def model (A B d x : ℝ) (j : ℕ) := A*x^j+B*(x-d)^j

public lemma model_sum (A B d x y : ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), y^i * model A B d x (j-i) * j.choose i) =
      model A B d (y+x) j := by
  unfold model
  rw [add_pow,add_sub_assoc,add_pow,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

public lemma extend (h : ∀ j, (average n j:ℝ) ≤ model A B d (budget n) j) (j : ℕ) :
    (average (n+1) j:ℝ) ≤ model A B d (budget (n+1)) j := by
  rw [average_succ,budget_succ,← model_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul (weight_bound n i) (h _) ?_ (pow_nonneg (amount_nonneg _) _)) (Nat.cast_nonneg _)
  exact_mod_cast (zero_lt_one.trans_le (average_one _ _)).le

public lemma damped (h : ∀ j, (average n j:ℝ) ≤ model A B d (budget n) j)
    (b : ∀ i, 0 < i → weight n i ≤ t*amount n ^ i)
    (t0 : 0 ≤ t) (j : ℕ) :
    (average (n+1) j:ℝ) ≤ (average n j:ℝ) + t * model A B d (budget (n+1)) j := by
  have u (r : ℕ) : 0 ≤ (average n r:ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (average_one n r)).le
  rw [average_step,budget_succ,← model_sum,Finset.sum_range_succ',mul_add]
  refine add_le_add le_rfl (le_add_of_le_of_nonneg ?_
    (mul_nonneg t0 (mul_nonneg (mul_nonneg (pow_nonneg (amount_nonneg _) _)
      ((u _).trans (h _))) (Nat.cast_nonneg _))))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (b _ (Nat.succ_pos i)) (h _) (u _)
      (mul_nonneg t0 (pow_nonneg (amount_nonneg _) _))) (Nat.cast_nonneg _)

public lemma select (h : ∀ j, (average n j:ℝ) ≤ model A B d (budget n) j)
    (b : ∀ i, 0 < i → weight n i ≤ t*amount n ^ i)
    (δ : d ≤ amount n) (a : 0 ≤ B) (t0 : 0 ≤ t) (t1 : t ≤ 1) (j : ℕ) :
    (average (n+1) j:ℝ) ≤ model (t*A) (B+1) d (budget (n+1)) j := by
  have l : budget n ≤ budget (n+1)-d := by rw [budget_succ]; linarith
  have w := (average_bound n j).trans (pow_le_pow_left₀ (budget_pos n).le l _)
  have v := mul_le_of_le_one_left (mul_nonneg a
    (pow_nonneg ((budget_pos n).le.trans l) j)) t1
  refine (damped h b t0 j).trans ?_
  unfold model
  linarith

public theorem selected {s : Finset ℕ} (l : ∀ i ∈ s, i < n)
    (b : ∀ i ∈ s, ∀ j, 0 < j → weight i j ≤ t*amount i ^ j)
    (δ : ∀ i ∈ s, d ≤ amount i) (t0 : 0 ≤ t) (t1 : t ≤ 1) (j : ℕ) :
    (average n j:ℝ) ≤ model (t^s.card) s.card d (budget n) j := by
  induction n generalizing s j with
  | zero =>
    have e : s = ∅ := Finset.eq_empty_of_forall_notMem fun i h ↦ (Nat.not_lt_zero i) (l i h)
    simpa only [e,Finset.card_empty,pow_zero,Nat.cast_zero,model,one_mul,zero_mul,add_zero]
      using average_bound 0 j
  | succ n ih =>
    by_cases h : n ∈ s
    · have v (j : ℕ) : (average n j:ℝ) ≤
          model (t^(s.erase n).card) (s.erase n).card d (budget n) j := by
        apply ih
        · intro i a
          obtain ⟨c,e⟩ := Finset.mem_erase.mp a
          exact lt_of_le_of_ne (Nat.le_of_lt_succ (l i e)) c
        · exact fun i a ↦ b i (Finset.mem_of_mem_erase a)
        exact fun i a ↦ δ i (Finset.mem_of_mem_erase a)
      have y := select v (b _ h) (δ _ h) (by positivity) t0 t1 j
      rwa [← pow_succ',← Nat.cast_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one h] at y
    exact extend (fun r ↦ ih (fun i a ↦ lt_of_le_of_ne (Nat.le_of_lt_succ (l i a))
      (by intro e; exact h (e ▸ a))) b δ r) j

public theorem selected_full (s : Finset ℕ)
    (b : ∀ i ∈ s, ∀ j, 0 < j → weight i j ≤ t*amount i ^ j)
    (δ : ∀ i ∈ s, d ≤ amount i) (t0 : 0 ≤ t) (t1 : t ≤ 1) (j : ℕ) :
    full j ≤ model (t^s.card) s.card d exponent j := by
  have h : Tendsto (fun n ↦ model (t^s.card) s.card d (budget n) j)
      atTop (𝓝 (model (t^s.card) s.card d exponent j)) :=
    ((budget_limit.pow j).const_mul _).add (((budget_limit.sub_const d).pow j).const_mul _)
  refine le_of_tendsto_of_tendsto (full_limit j) h ?_
  filter_upwards [(eventually_all_finset s).mpr (fun i _ ↦ eventually_gt_atTop i)] with n l
  exact selected l b δ t0 t1 j

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
