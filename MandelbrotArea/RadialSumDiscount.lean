module

public import MandelbrotArea.RadialSumGap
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

/-!
# The smoothing deficit dominates the quadrature error at every period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

public lemma contraction (a : 0 < x) (v : x ≤ y) (b : 0 < k) (t : k ≤ m)
    (U : ↑components) (i : ℕ) :
    part U x y k i ≤ shellRadius m (2*x) * full U x y i := by
  rcases i.eq_zero_or_pos with rfl|u
  · simp [part,full,response]
  have h : 0 < m := b.trans_le t
  have z : shellRadius k (2*i*x) ≤ shellRadius m (2*x) := by
    rw [shellRadius,shellRadius,Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by exact_mod_cast t)
    nth_rw 1 [← mul_one (2:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by norm_num)) a.le
  have p : 0 ≤ 2*i*y - 2*i*x := sub_nonneg.mpr (mul_le_mul_of_nonneg_left v (by positivity))
  rw [part,full,← mul_assoc,mul_comm (shellRadius _ _)]
  exact mul_le_mul_of_nonneg_right
    ((squeeze b _ _).trans (mul_le_mul_of_nonneg_left z p)) (sq_nonneg _)

public theorem smoothing (h : 0 < m) (a : 0 < x) (v : x ≤ y) :
    smoothed m x - smoothed m y ≤
      shellRadius m (2*x) * ((2*(y-x)/π) * volume.real (test m)) := by
  rw [smoothed,smoothed,← Finset.sum_sub_distrib,← families_sum h,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro U e
  have b := times h e
  rw [← mul_sub]
  exact hasSum_le (contraction a v b (Nat.div_le_self _ _) U) (earn_sum U a v b)
    ((full_sum U x y).mul_left _)

public lemma base (h : 0 < m) :
    3/2 ≤ (2 * Real.log 16 / π) * volume.real (test m) := by
  have y : layer 1 ⊆ test m := fun _ e ↦ (test_of_layer e _).mpr ⟨h,one_dvd m⟩
  have a := measureReal_mono y (measure_ne_top_of_subset (test_subset m) Interior.finite_M)
  rw [layer_one,Interior.cardioid_area] at a
  have p : 2 ≤ Real.log 16 := by
    have r := log_min (d:=16) le_rfl
    norm_num only [Nat.cast_ofNat] at r
    linarith only [r,four]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a
    (show 0 ≤ 2 * Real.log 16 / π by positivity))
  field_simp
  linarith

public lemma discount (h : 0 < m) :
    4 / (m+4:ℝ) ≤ 1 - shellRadius m (2 * Real.log 16) := by
  have p : 2 ≤ Real.log 16 := by
    have r := log_min (d:=16) le_rfl
    norm_num only [Nat.cast_ofNat] at r
    linarith only [r,four]
  have v : 0 < (m:ℝ) := by positivity
  have l := Real.add_one_le_exp (2 * Real.log 16 / m)
  have t : (4:ℝ) / m + 1 ≤ Real.exp (2 * Real.log 16 / m) :=
    le_trans (add_le_add (div_le_div_of_nonneg_right (by linarith) v.le) le_rfl) l
  rw [shellRadius,neg_div,Real.exp_neg,le_sub_iff_add_le,← one_div (Real.exp _)]
  refine (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) t)).trans_eq ?_
  field_simp
  ring

public theorem below_test (h : 0 < m) :
    difference m < (2 * Real.log 16 / π) * volume.real (test m) := by
  have y : Real.log 256 = Real.log 16 + Real.log 16 := by
    rw [show (256:ℝ) = 16 * 16 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have v : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have i := smoothing h v (show Real.log 16 ≤ Real.log 256 by rw [y]; linarith)
  rw [sub_eq_of_eq_add y] at i
  have b := mul_le_mul (discount h) (base h) (by norm_num)
    (le_trans (by positivity) (discount h))
  have d : 4 / (m+4:ℝ) * (3/2) = 6 / (m+4:ℝ) := by ring
  rw [d] at b
  linarith only [paired_error h,b,i]

public theorem below (h : 0 < m) :
    difference m < (2 * Real.log 16 / π) * volume.real attracting := by
  have t := measureReal_mono (show test m ⊆ attracting from subset_iUnion test m)
    (measure_ne_top_of_subset all_subset Interior.finite_M)
  exact (below_test h).trans_le (mul_le_mul_of_nonneg_left t (by positivity))

/-- An exact supremum with no regularization or auxiliary error term. -/
public theorem least : IsLUB (range difference) ((2 * Real.log 16 / π) * volume.real attracting) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    rcases n.eq_zero_or_pos with rfl|h
    · simp only [difference,scatter,Nat.cast_zero,div_zero,sub_zero]
      positivity
    · exact (below h).le
  · intro w u
    exact le_of_tendsto factorial (Eventually.of_forall fun n ↦ u (mem_range_self _))

public theorem supremum :
    sSup (range difference) = (2 * Real.log 16 / π) * volume.real attracting :=
  least.csSup_eq (range_nonempty _)

public theorem unweighted_sup :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      (↑(-(π / Real.log 16) * sSup (range difference)):ℂ) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  have l : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have v : -(π / Real.log 16) *
      ((2 * Real.log 16 / π) * volume.real attracting) = -2 * volume.real attracting := by
    field_simp
  rw [y,supremum,v]
  push_cast
  rfl

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
