module

public import MandelbrotArea.Extension
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# How the real endpoint is approached

The size of the error is comparable, with explicit absolute constants,
to a truncated first moment of the period areas.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def loss (x : ℝ) (q : ℕ) := (1-x^q)/(1+x^q)

private lemma bernoulli {x : ℝ} (h : 0 ≤ x) (q : ℕ) :
    (1 + (q:ℝ)*(1-x)) * x^q ≤ 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ,pow_succ',← mul_assoc]
    have e : (1+((q:ℝ)+1)*(1-x))*x ≤ 1+q*(1-x) := by
      linarith only [mul_nonneg (show 0 ≤ (q:ℝ)+1 by positivity) (sq_nonneg (1-x))]
    exact (mul_le_mul_of_nonneg_right e (pow_nonneg h q)).trans ih

public lemma loss_bounds {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) (q : ℕ) :
    min 1 ((q:ℝ)*(1-x)) / 3 ≤ loss x q ∧ loss x q ≤ min 1 ((q:ℝ)*(1-x)) := by
  have a := pow_nonneg h q
  have b := pow_le_one₀ h h1 (n := q)
  have p : 0 < 1+x^q := by positivity
  have t := bernoulli h q
  have t' : 1-x^q ≤ (q:ℝ)*(1-x) := by
    have le : (∑ i ∈ Finset.range q, x^i) ≤ q := by
      simpa using Finset.sum_le_sum (s := Finset.range q)
        (fun i _ ↦ pow_le_one₀ h h1 (n := i))
    rw [← geom_sum_mul_neg]
    exact mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h1)
  unfold loss
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<3) p]
    rcases le_total 1 ((q:ℝ)*(1-x)) with l | l
    · rw [min_eq_left l]
      linarith [mul_le_mul_of_nonneg_right l a]
    · rw [min_eq_right l]
      have u := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr b)
      linarith
  · exact le_min ((div_le_iff₀ p).mpr (by linarith))
      ((div_le_self (sub_nonneg.mpr b) (by linarith)).trans t')

public lemma loss_sum {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) :
    Summable (fun q ↦ area q * loss x q) := by
  apply area_sum.of_nonneg_of_le
  · intro q
    exact mul_nonneg (area_nonneg q) (div_nonneg
      (sub_nonneg.mpr (pow_le_one₀ h h1)) (by positivity))
  · intro q
    exact mul_le_of_le_one_right (area_nonneg q)
      ((loss_bounds h h1 q).2.trans (min_le_left _ _))

public theorem endpoint_error {x : ℝ} (h : 0 ≤ x) (h1 : x < 1) :
    (∑' q, area q) - (2 * L x - 4 * L (x^2)) = ∑' q, area q * loss x q := by
  have e (q : ℕ) : area q * (2*x^q/(1+x^q)) = area q - area q * loss x q := by
    unfold loss
    have p : 0 < 1+x^q := by positivity
    field_simp
    ring
  rw [lambert_difference h h1]
  change _ - (∑' q, area q * _) = _
  simp only [e,area_sum.tsum_sub (loss_sum h h1.le),sub_sub_cancel]

@[expose] public def truncated (x : ℝ) :=
  ∑' q, area q * min 1 ((q:ℝ)*(1-x))

public theorem approach {x : ℝ} (h : 0 ≤ x) (h1 : x < 1) :
    truncated x / 3 ≤ (∑' q, area q) - (2 * L x - 4 * L (x^2)) ∧
      (∑' q, area q) - (2 * L x - 4 * L (x^2)) ≤ truncated x := by
  have sm : Summable (fun q ↦ area q * min 1 ((q:ℝ)*(1-x))) :=
    area_sum.of_nonneg_of_le
      (fun q ↦ mul_nonneg (area_nonneg q) (le_min zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1.le))))
      (fun q ↦ mul_le_of_le_one_right (area_nonneg q) (min_le_left _ _))
  rw [endpoint_error h h1, truncated, ← tsum_div_const]
  constructor
  · refine (sm.div_const 3).tsum_le_tsum ?_ (loss_sum h h1.le)
    intro q
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (loss_bounds h h1.le q).1 (area_nonneg q)
  · exact (loss_sum h h1.le).tsum_le_tsum
      (fun q ↦ mul_le_mul_of_nonneg_left (loss_bounds h h1.le q).2 (area_nonneg q)) sm

end
end MandelbrotArea.Periods
