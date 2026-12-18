module

public import MandelbrotArea.LocalZero
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A variation bound for sums of squares of analytic functions
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

open scoped ComplexConjugate

@[expose] public def pair (x y z : ℂ) := if ‖y‖ ≤ ‖x‖ then z * conj (x+y) else -(z * conj (x+y))

public lemma pair_analytic (x y : ℂ) (l : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t ↦ pair x y (f t)) z := by
  by_cases h : ‖y‖ ≤ ‖x‖
  · simp only [pair,ite_eq_left h]
    exact l.mul analyticAt_const
  simp only [pair,ite_eq_right h]
  exact (l.mul analyticAt_const).neg

public lemma pair_bound (x y z : ℂ) :
    ‖pair x y z‖ ≤ ‖z‖^2 + (‖x‖^2+‖y‖^2)/2 := by
  have v : ‖z * conj (x+y)‖ ≤ ‖z‖^2 + (‖x‖^2+‖y‖^2)/2 := by
    rw [norm_mul,Complex.norm_conj]
    linarith only [mul_le_mul_of_nonneg_left (norm_add_le x y) (norm_nonneg z),
      sq_nonneg (‖z‖-‖x‖),sq_nonneg (‖z‖-‖y‖)]
  unfold pair
  split
  · exact v
  rw [norm_neg];exact v

public lemma pair_change (x y : ℂ) :
    (pair x y x - pair x y y).re = |‖x‖^2-‖y‖^2| := by
  have t : (x * conj (x+y) - y * conj (x+y)).re = ‖x‖^2-‖y‖^2 := by
    rw [map_add,mul_add,mul_add,Complex.mul_conj,Complex.mul_conj]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  by_cases l : ‖y‖ ≤ ‖x‖
  · simp only [pair,ite_eq_left l,t,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) l 2))]
  simp only [pair,ite_eq_right l,neg_sub_neg,← neg_sub (x * conj _) (y * conj _),
    Complex.neg_re,t,abs_of_nonpos (sub_nonpos.mpr
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge l) 2))]

public lemma weighted (p : 0 ≤ r) (x y : ℂ) :
    ((r:ℂ)*pair x y x - r*pair x y y).re = |r*‖x‖^2-r*‖y‖^2| := by
  rw [← mul_sub,Complex.re_ofReal_mul,pair_change,← mul_sub,abs_mul,abs_of_nonneg p]

end
end MandelbrotArea.Periods.Perturbation
