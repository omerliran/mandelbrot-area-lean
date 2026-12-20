module

public import MandelbrotArea.PassageRadius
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
# Total coefficient size between consecutive squared cutoffs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}
@[expose] public def start (k : ℕ) := 2^k+1

@[expose] public def block (k : ℕ) :=
  ∑ n ∈ Finset.Ico (start k) (start (2*k)), weight n

public lemma increasing : Monotone start := by
  intro k m v
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) v) _

public lemma harmonic (k m : ℕ) :
    ∑ n ∈ Finset.Ico (start k) (start (k+m)), (1:ℝ)/n ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,← Finset.sum_Ico_consecutive _ (increasing (Nat.le_add_right k m))
      (increasing (Nat.le_succ _)),Nat.cast_succ]
    apply add_le_add ih
    let u := 2^(k+m)
    have p : 0 < u := by unfold u;positivity
    have X : start (k+m+1) = u+u+1 := by rw [start,pow_succ,Nat.mul_two]
    rw [X]
    apply le_trans (Finset.sum_le_sum (g:=fun _ ↦ (1:ℝ)/u) ?_)
    · rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,
        show u+u+1-start (k+m) = u by change u+u+1-(u+1)=u;omega]
      exact le_of_eq (by field_simp)
    intro n r
    have e : u+1 ≤ n := (Finset.mem_Ico.mp r).1
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_of_succ_le e)

/-- Weighted AM-GM on the coefficient interval. -/
public lemma trade (x : ℝ) (p : 0 < x) (i : 0 < n) :
    2*‖(b n : ℂ)‖ ≤ x*weight n + x⁻¹*(1/(n:ℝ)) := by
  have t : 0 < (n:ℝ) := by positivity
  have H : weight n = (n:ℝ) * ‖(b n:ℂ)‖^2 := by rw [weight,Complex.norm_ratCast,sq_abs]
  rw [H]
  apply le_of_mul_le_mul_left _ (mul_pos p t)
  have v : x*n*(x⁻¹*(1/(n:ℝ))) = 1 := by field_simp
  linarith only [v,sq_nonneg (x*n*‖(b n:ℂ)‖-1)]

public lemma budget (p : 0 < k) (h : (k:ℝ)^3 * block k ≤ 1/10^6) :
    ∑ n ∈ Finset.Ico (start k) (start (2*k)), ‖(b n:ℂ)‖ ≤ 1/(1000*k:ℝ) := by
  let x := 1000*(k:ℝ)^2
  have P : 0 < x := by unfold x;positivity
  have A := Finset.sum_le_sum (s:=Finset.Ico (start k) (start (2*k)))
    (fun n m ↦ trade x P (n:=n) (lt_of_lt_of_le
      (by unfold start;positivity : 0 < start k) (Finset.mem_Ico.mp m).1))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at A
  have f := harmonic k k
  rw [← two_mul] at f
  have E : x*block k ≤ 1/(1000*k:ℝ) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1000*k)]
    unfold x
    linarith only [h]
  have K : x⁻¹*(k:ℝ) = 1/(1000*k:ℝ) := by unfold x;field_simp
  unfold block at E
  linarith only [A,E,K,mul_le_mul_of_nonneg_left f (inv_pos.mpr P).le]

end
end MandelbrotArea.Passage
