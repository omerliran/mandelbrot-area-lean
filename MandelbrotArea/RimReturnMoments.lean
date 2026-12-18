module

public import MandelbrotArea.RimReturnCoefficients
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Prefix bounds for the reciprocal weights
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

/-- Signed sum of the reciprocal coefficients up to depth i. -/
@[expose] public def reciprocalSum (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range i, Records.reverse q t j

variable {R : ℝ} {g : ℂ → ℂ}

namespace Protected
variable (h : Protected t q z R g)
include h

public lemma radius (p : 0 < q) : 1 ≤ 4*R*|D q (q-1) t| := by
  rw [D_abs h.shadow p]
  exact h.product

public theorem prefix_bound (p : i < q) : |reciprocalSum q i t| ≤ 8*|D q (q-1) t| := by
  have b := h.radius (by omega)
  have u : R * |reciprocalSum q i t| ≤ 2 := (h.weight_sum p).1
  linarith only [mul_le_mul_of_nonneg_right b (abs_nonneg (reciprocalSum q i t)),
    mul_le_mul_of_nonneg_right u (abs_nonneg (D q (q-1) t))]

public theorem square_sum (p : i < q) :
    ∑ j ∈ Finset.range i, Records.reverse q t j ^ 2 ≤ 16 * D q (q-1) t ^ 2 := by
  have b := pow_le_pow_left₀ (by norm_num) (h.radius (by omega)) 2
  rw [mul_pow,mul_pow,sq_abs,one_pow] at b
  have a := (h.weight_sum p).2
  linarith only [mul_le_mul_of_nonneg_right b
    (show 0 ≤ ∑ j ∈ Finset.range i, Records.reverse q t j ^ 2 by positivity),
    mul_le_mul_of_nonneg_right a (sq_nonneg (D q (q-1) t))]

public theorem point (p : i < q-1) :
    |Records.reverse q t i| ≤ 4*|D q (q-1) t| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_abs]
  have a := h.square_sum (show i+1 < q by omega)
  rw [Finset.sum_range_succ] at a
  linarith only [a,show 0 ≤ ∑ j ∈ Finset.range i, Records.reverse q t j ^ 2 by positivity]

end Protected

end Inverse

end
end MandelbrotArea.Rigidity.Segment
