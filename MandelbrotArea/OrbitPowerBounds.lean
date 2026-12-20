module

public import MandelbrotArea.OrbitPowerExponent
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial upper bounds in two ranges
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/-- The part of the symmetric inequality coming from the
two separate powers and from their product. -/
@[expose] public def singleTerm (a x : ℝ) :=
  (x*(2-x))^2*(16/27)*(1+a*(2*x-1))

@[expose] public def productTerm (a t : ℝ) :=
  (1-t)*(2+t)^2*t*(256/729)*(1+a*(4*t-1))

@[expose] public def outer (a b : ℝ) :=
  singleTerm a b + (1-b)^2*(1+b)^2*(1+a*((1-b)-1)) + productTerm a (b*(1-b))

@[expose] public def inner (a b : ℝ) :=
  singleTerm a b + singleTerm a (1-b) + productTerm a (b*(1-b))

/-- Either upper bound is affine in the unknown exponent fraction. -/
public lemma interpolate (f : ℝ → ℝ)
    (j : ∀ a, f a = (28-36*a)*f (3/4)+(36*a-27)*f (7/9))
    (h : f (3/4) ≤ 1) (g : f (7/9) ≤ 1) : f fraction ≤ 1 := by
  rw [j fraction]
  linarith only [mul_le_mul_of_nonneg_left h
    (by linarith only [fraction_limits.2] : 0 ≤ 28-36*fraction),
    mul_le_mul_of_nonneg_left g
    (by linarith only [fraction_limits.1] : 0 ≤ 36*fraction-27)]

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
