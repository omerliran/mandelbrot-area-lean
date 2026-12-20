module

public import MandelbrotArea.PassageProgression
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A cubic logarithmic lower bound along a sequence of radii
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}
public lemma half (a : 0 ≤ r) (b : r ≤ 1) (d : 1 ≤ (n:ℝ)*(1-r)) :
    1 ≤ 2*(1-r^n) := by
  have v := one_add_mul_le_pow (show -2 ≤ 1-r by linarith) n
  have p : r^n * (1+(1-r))^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg a (by linarith)) (by nlinarith)
  have e : 2 ≤ (1+(1-r))^n := (by linarith : (2:ℝ) ≤ 1+n*(1-r)).trans v
  linarith only [p,mul_le_mul_of_nonneg_left e (pow_nonneg a n)]

public theorem damped (v : r ∈ Ioo (0:ℝ) 1) (d : 1 ≤ (2:ℝ)^k*(1-r)) :
    block k ≤ 2*(F 1-F r) := by
  have t := Damped.power_sum weight_nn weight_sum v
  have f := weight_sum.sub t
  have g (n : ℕ) : 0 ≤ weight n - weight n*r^n :=
    sub_nonneg.mpr (mul_le_of_le_one_right (weight_nn n) (pow_le_one₀ v.1.le v.2.le))
  unfold F Damped.series
  simp only [one_pow,mul_one]
  rw [← weight_sum.tsum_sub t]
  apply le_trans _ (mul_le_mul_of_nonneg_left (f.sum_le_tsum
    (Finset.Ico (start k) (start (2*k))) (fun n _ ↦ g n)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have e : (2:ℝ)^k ≤ n := by exact_mod_cast (Nat.le_of_succ_le (Finset.mem_Ico.mp hn).1)
  have m := d.trans (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr v.2.le))
  linarith only [mul_le_mul_of_nonneg_left (half v.1.le v.2.le m) (weight_nn n)]

public lemma gap (p : 1 ≤ k) :
    block k ≤ 2*(F 1-F (1-((2:ℝ)^k)⁻¹)) := by
  have m : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) (by omega)
  apply damped
  · exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ m),sub_lt_self _ (by positivity)⟩
  rw [sub_sub_cancel,mul_inv_cancel₀ (by positivity)]

public theorem gap_frequently :
    ∃ᶠ k : ℕ in atTop,
      1/(2*10^6) < (k:ℝ)^3 * (F 1-F (1-((2:ℝ)^k)⁻¹)) := by
  apply (frequent.and_eventually (eventually_ge_atTop 1)).mono
  rintro k ⟨h,v⟩
  linarith only [h,mul_le_mul_of_nonneg_left (gap v) (by positivity : (0:ℝ) ≤ (k:ℝ)^3)]

end
end MandelbrotArea.Passage
