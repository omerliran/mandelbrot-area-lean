module

public import MandelbrotArea.RadialSumParseval
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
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
# A geometric error independent of any boundary regularity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

public lemma four : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith only [Real.exp_one_lt_d9]

public lemma tail_weight (b : 0 < k) :
    (1 - shellRadius k (Real.log 4))⁻¹ ≤ 2 * (k:ℝ) := by
  have p : 0 < (k:ℝ) := by positivity
  have a : (1:ℝ) ≤ k := by exact_mod_cast b
  have y : 1 + (k:ℝ)⁻¹ ≤ Real.exp (Real.log 4 / k) := by
    have t := div_le_div_of_nonneg_right four.le p.le
    rw [one_div] at t
    linarith only [t,Real.add_one_le_exp (Real.log 4 / k)]
  have z : shellRadius k (Real.log 4) ≤ (k:ℝ)/(k+1:ℝ) := by
    rw [shellRadius,neg_div,Real.exp_neg]
    rw [← one_div]
    refine (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 1 + (k:ℝ)⁻¹) y).trans_eq ?_
    field_simp
  have g : 1 / (k+1:ℝ) ≤ 1 - shellRadius k (Real.log 4) := by
    rw [le_sub_iff_add_le]
    refine (add_le_add le_rfl z).trans_eq ?_
    rw [← add_div,add_comm,div_self (by positivity)]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) g).trans (by rw [one_div,one_div,inv_inv]; linarith)

public theorem patch_bound (U : ↑components) (h : 0 < m) (b : 0 < k)
    (v : 2 * Real.log 4 ≤ x) :
    ‖patch U k m x - (↑((k:ℝ) * diagonal U (shellRadius k x)):ℂ)‖ * 4^m ≤
      288 * (k:ℝ)^3 := by
  have l := zero_lt_one.trans four
  have a : 0 < x := lt_of_lt_of_le (by positivity) v
  have p : 0 < (k:ℝ) := by positivity
  let s := Real.exp (Real.log 4 / k)
  have t : 1 ≤ s := Real.one_le_exp (div_nonneg l.le p.le)
  have i : s ^ (k*m) = 4^m := by
    rw [pow_mul]
    unfold s
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ p.ne',Real.exp_log (by norm_num)]
  have u : shellRadius k x * s ≤ shellRadius k (Real.log 4) := by
    unfold shellRadius s
    rw [← Real.exp_add,Real.exp_le_exp,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) p.le
  have y := alias_bound U (radius_pos k x).le (radius_lt b a) t u (radius_lt b l)
    (Nat.mul_pos b h)
  rw [i] at y
  have j := tail_weight b
  have z : 0 ≤ (1-shellRadius k (Real.log 4))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (radius_lt b l).le)
  rw [patch,Complex.ofReal_mul,Complex.ofReal_natCast,← mul_sub,norm_mul,Complex.norm_natCast,
    mul_assoc]
  refine (mul_le_mul_of_nonneg_left y p.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul j j z (by positivity)) (show (0:ℝ) ≤ 72 by norm_num)) p.le).trans_eq ?_
  ring

@[expose] public def smoothed (m : ℕ) (x : ℝ) :=
  ∑ U ∈ families m, (↑(m / period U):ℝ) * diagonal U (shellRadius (m / period U) x)

@[expose] public def loss (m : ℕ) := 288 * ((m:ℝ)^3 / 2^m)

public theorem mesh_error (h : 0 < m) (v : 1 < d) (l : 2 * Real.log 4 ≤ Real.log d) :
    |scatter m d - smoothed m (Real.log d)| ≤ loss m := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,scatter_eq h v,smoothed,
    Complex.ofReal_sum,← Finset.sum_sub_distrib]
  have b : (0:ℝ) < 4^m := by positivity
  apply le_of_mul_le_mul_right _ b
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) b.le).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _U ∈ families m, 288 * (m:ℝ)^3 := by
      refine Finset.sum_le_sum fun U e ↦ (patch_bound U h (times h e) l).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.div_le_self m (period U)) _) (by norm_num)
    _ ≤ 2^m * (288 * (m:ℝ)^3) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have z : (families m).card ≤ 2^m :=
        (families_bound h).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) (by positivity)
    _ = loss m * 4^m := by
      rw [loss,show (4:ℝ)=2*2 by norm_num,mul_pow]
      field_simp

public lemma loss_limit : Tendsto loss atTop (𝓝 0) := by
  have y := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).const_mul 288
  rw [mul_zero] at y
  exact y

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
