module

public import MandelbrotArea.RadialSumSharp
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
# A global finite bound for both quadratures
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

public lemma radius_log (b : 0 < k) (e : 0 < d) :
    shellRadius k (Real.log d)^k = (d:ℝ)⁻¹ := by
  rw [shellRadius,← Real.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast b.ne'),
    Real.exp_neg,Real.exp_log (by positivity)]

public lemma inverse_gap (b : 0 < k) (v : 16 ≤ d) :
    (1 - shellRadius k (Real.log d))⁻¹ ≤ (9/8) * (k:ℝ) := by
  have y := radius_pos k (Real.log d)
  have a : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have z := radius_lt b (Real.log_pos a)
  have t := one_add_mul_le_pow
    (show -2 ≤ shellRadius k (Real.log d)-1 by linarith) k
  rw [add_sub_cancel, radius_log b (by omega)] at t
  have i : (d:ℝ)⁻¹ ≤ 1/16 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast v)
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr z)]
  linarith only [i,t]

public theorem sharp_patch (U : ↑components) (h : 0 < m) (b : 0 < k) (v : 16 ≤ d) :
    ‖patch U k m (Real.log d) -
      (↑((k:ℝ) * diagonal U (shellRadius k (Real.log d))):ℂ)‖ ≤
      11 * (k:ℝ)^3 / (d:ℝ)^m := by
  have z := radius_lt b (Real.log_pos
    (show 1 < (d:ℝ) by exact_mod_cast (show 1 < d by omega)))
  have p : 0 < d := by omega
  have t := exact_alias U (radius_pos _ _).le z (Nat.mul_pos b h)
  rw [pow_mul,radius_log b p,inv_pow] at t
  rw [patch,Complex.ofReal_mul,Complex.ofReal_natCast,← mul_sub,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans ?_
  have y := pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr z.le)) (inverse_gap b v) 2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y
    (show 0 ≤ 8*((d:ℝ)^m)⁻¹ by positivity)) (Nat.cast_nonneg k)).trans ?_
  field_simp
  norm_num

public theorem sharp_mesh (h : 0 < m) (v : 16 ≤ d) :
    |scatter m d - smoothed m (Real.log d)| ≤
      2^(m-1) * (11 * (m:ℝ)^3 / (d:ℝ)^m) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    scatter_eq h (by omega : 1 < d),smoothed,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _U ∈ families m, (11 * (m:ℝ)^3 / (d:ℝ)^m) := by
      refine Finset.sum_le_sum fun U e ↦ (sharp_patch U h (times h e) v).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.div_le_self m (period U)) _) (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast families_bound h) (by positivity)

public lemma fast (h : 0 < m) : (m:ℝ)^3 * (m+4) ≤ 8^m := by
  by_cases e : m = 1
  · norm_num [e]
  have a : 2 ≤ m := by omega
  clear h e
  induction m,a using Nat.le_induction with
  | base => norm_num
  | succ m t ih =>
    have v : 2 ≤ (m:ℝ) := by exact_mod_cast t
    rw [Nat.cast_succ,pow_succ (8:ℝ)]
    calc
      _ ≤ ((3/2 : ℝ) * m)^3 * (2*(m+4)) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
          (by positivity) (by positivity)
      _ = (m:ℝ)^3 * (m+4) * (27/4) := by ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by norm_num) (by positivity)

public lemma combined (h : 0 < m) :
    2^(m-1) * (11 * (m:ℝ)^3 / 16^m) + 2^(m-1) * (11 * (m:ℝ)^3 / 256^m) <
      6 / (m+4:ℝ) := by
  have a : (16:ℝ) ≤ 16^m := le_self_pow₀ (by norm_num) h.ne'
  have b : (2:ℝ)^(m-1) * 8^m = 16^m/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_right_comm,← pow_succ,Nat.sub_add_cancel h,
      ← mul_pow]
    norm_num
  calc
    _ < 6 * (m:ℝ)^3 / 8^m := by
      rw [lt_div_iff₀ (by positivity : (0:ℝ) < 8^m),← mul_add,mul_right_comm,b,
        show (256:ℝ) = 16 * 16 by norm_num,mul_pow]
      field_simp
      linarith only [a]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [fast h]

public theorem paired_error (h : 0 < m) :
    difference m - (smoothed m (Real.log 16) - smoothed m (Real.log 256)) <
      6 / (m+4:ℝ) := by
  have a := sharp_mesh (d:=16) h le_rfl
  have b := sharp_mesh (d:=256) h (by decide)
  norm_num only [Nat.cast_ofNat] at a b
  have t := (add_le_add (le_trans (le_abs_self _) a) (le_trans (neg_le_abs _) b)).trans_lt
    (combined h)
  rw [difference]
  linarith only [t]

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
