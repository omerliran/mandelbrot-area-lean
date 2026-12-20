module

public import MandelbrotArea.PassageDamped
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
# Divergence of the third logarithmic moment at the area endpoint
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

open Real

public lemma log_block (k : ℕ) :
    (k*log 2:ℝ)^3 * block k ≤
      ∑ n ∈ Finset.Ico (start k) (start (2*k)), (log n)^3 * weight n := by
  rw [block,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n v
  have t : (2:ℝ)^k ≤ n := by exact_mod_cast (Nat.le_of_succ_le (Finset.mem_Ico.mp v).1)
  have p := log_le_log (by positivity) t
  rw [log_pow] at p
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) p _)
    (weight_nn n)

/-- The third logarithmic moment of the Grönwall coefficients is infinite. -/
public theorem third_moment :
    ¬ Summable (fun n : ℕ ↦ (log n)^3 * weight n) := by
  intro h
  have p := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (log 2 ^ 3 * (1/10^6)) (by positivity)
  obtain ⟨k,m,v⟩ := (frequent.and_eventually (eventually_ge_atTop (s.sup id))).exists
  have u := hs (Finset.Ico (start k) (start (2*k))) (Finset.disjoint_left.mpr (by
    intro n hn sn
    have b : n ≤ k := (show n ≤ s.sup id from Finset.le_sup (f:=id) sn).trans v
    exact (Nat.not_le_of_gt ((Nat.lt_two_pow_self (n:=k)).trans
      (show 2^k < n from (Finset.mem_Ico.mp hn).1))) b))
  have a := (log_block k).trans_lt ((le_abs_self _).trans_lt u)
  rw [mul_pow] at a
  linarith only [a, mul_lt_mul_of_pos_left m (pow_pos p 3)]

public theorem no_cubic_decay :
    ¬Tendsto (fun s ↦ s ^ 3 * Damped.V weight 0 s) atTop (𝓝 0) := by
  intro h
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  have u := h.comp (tendsto_natCast_atTop_atTop.atTop_mul_const lp)
  obtain ⟨k,m,v⟩ := (gap_frequently.and_eventually
    (u.eventually (gt_mem_nhds (by positivity : (0:ℝ) < log 2^3*(1/(2*10^6)))))).exists
  change (k*log 2:ℝ)^3 * Damped.V weight 0 (k*log 2) < _ at v
  rw [Damped.V_zero,Damped.point,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
    mul_pow] at v
  unfold F at m
  linarith only [v,mul_lt_mul_of_pos_left m (pow_pos lp 3)]

end
end MandelbrotArea.Passage
