module

public import MandelbrotArea.DiametricMaximum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Balancing the two real derivative costs
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

@[expose] public def split (x : ℝ) := 13/14*x

public lemma split_pos (p : 0 < x) : 0 < split x := by unfold split; positivity

public lemma tangent (p : 0 ≤ x) :
    (1+x)^13 ≤ (1+split x)^14 := by
  have y : 0 < 1+x := by positivity
  have a := one_add_mul_le_pow
    (show (-2:ℝ) ≤ -x/(14*(1+x)) by rw [le_div_iff₀ (by positivity)];linarith) 14
  push_cast at a
  rw [show 1+14*(-x/(14*(1+x)))=1/(1+x) by field_simp;ring,
      show 1+ -x/(14*(1+x))=(1+split x)/(1+x) by unfold split;field_simp;ring,
      div_pow,le_div_iff₀ (by positivity),pow_succ,← mul_assoc,
      mul_right_comm,one_div,inv_mul_cancel₀ y.ne',one_mul] at a
  exact a

public lemma near (p : 0 ≤ x) :
    ((1+x)^2)^13 ≤ (1+split x)^28 := by
  rw [← pow_mul,show (2:ℕ)*13 = 13*2 by decide,pow_mul,
    show (28:ℕ)=14*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (tangent p) 2

public lemma far (p : 0 < x) (l : x ≤ 1) :
    (2*(1+x^2)/x^2)^13 * (split x)^28 ≤ (1+split x)^28 := by
  refine le_trans ?_ (near p.le)
  have u := maximum p.le l
  rw [scalar,quotient,div_pow (1+x^2) ((1+x)^2) 13,← mul_div_assoc,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul] at u
  rw [split,div_pow,mul_pow,mul_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u
    (by positivity : 0 ≤ (x^2)^13))
  ring

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
