module

public import MandelbrotArea.PassageSquares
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
# From the exterior Laurent series to the finite radial comparison
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

/-- The exterior Laurent expansion with its leading pole removed. -/
public theorem laurent (p : z ≠ 0) (m : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (b n:ℂ) * z^n) (param z-z⁻¹) := by
  have S := Complex.hasSum_taylorSeries_on_ball
    (pray_analyticOnNhd (d:=2)).differentiableOn (mem_ball_zero_iff.mpr m)
  have T := ((hasSum_nat_add_iff' 1).mpr S).mul_left z⁻¹
  simp only [Finset.sum_range_one,sub_zero,pow_zero,iteratedDeriv_zero,Nat.factorial_zero,
    Nat.cast_one,inv_one,one_smul,pray_zero] at T
  rw [param,← mul_sub_one]
  apply T.congr_fun
  intro n
  rw [b_correct,bcoeff,pow_succ,smul_eq_mul,smul_eq_mul,div_eq_mul_inv]
  field_simp

@[expose] public def change (r : ℝ) (z : ℂ) (n : ℕ) :=
  (b n:ℂ) * (z^n-((r:ℂ)*z)^n)

public lemma change_sum (p : z ≠ 0) (m : ‖z‖ < 1) (a : 0 < r) (u : r ≤ 1) :
    HasSum (change r z)
      (param z-z⁻¹ - (param ((r:ℂ)*z) - ((r:ℂ)*z)⁻¹)) := by
  have q := mul_ne_zero (Complex.ofReal_ne_zero.mpr a.ne') p
  have v : ‖(r:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_of_nonneg a.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) u).trans_lt m
  exact ((laurent p m).sub (laurent q v)).congr_fun (fun _ ↦ by simp [change,mul_sub])

public lemma short_part (m : ‖z‖ ≤ 1) (p : 0 < k) :
    ∑ n ∈ Finset.range (start k), ‖change (cut (2*k)) z n‖ ≤ 2/(4^k:ℝ) := by
  let r := cut (2*k)
  have g := cut_mem (k:=2*k) (by omega)
  have h : 0 < r := lt_of_lt_of_le (by norm_num) g.1
  have H (n : ℕ) (e : n ∈ Finset.range (start k)) :
      ‖change r z n‖ ≤ (2:ℝ)^k*(1-r) := by
    have t : (n:ℝ) ≤ 2^k := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp e)
    by_cases f : n = 0
    · rw [change,f,pow_zero,pow_zero,sub_self,mul_zero,norm_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr g.2.le)
    rw [change,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (small (Nat.pos_of_ne_zero f))).trans
      ((power_cost h.le g.2.le m n).2.trans (mul_le_mul_of_nonneg_right t
        (sub_nonneg.mpr g.2.le)))
  apply (Finset.sum_le_card_nsmul _ _ _ H).trans
  rw [Finset.card_range,nsmul_eq_mul,start]
  push_cast
  rw [show 1-r = ((4:ℝ)^(2*k))⁻¹ by unfold r cut;ring,mul_comm 2 k,pow_mul]
  have X : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2:ℝ)*2^k)*(2^k*((4^k)^2)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2/(4^k:ℝ) := by
      rw [← mul_assoc, mul_assoc 2, ← mul_pow,show (2:ℝ)*2=4 by norm_num]
      field_simp

end
end MandelbrotArea.Passage
