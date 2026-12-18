module

public import MandelbrotArea.RimReturnMoments
public import MandelbrotArea.RimReturnRiccatiCoverage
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
# Second variation via signed prefix sums
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

/-- Correction due to mixed reciprocal weights. -/
@[expose] public def mixed (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range i, price q j t * prefixD q j t *
    (Records.reverse q t j - reciprocalSum q j t)

public lemma product_price (q i : ℕ) (t : ℝ) :
    price q i t = Records.reverse q t i * prefixD q i t := by
  rw [price,Records.reverse]
  ring

variable (h : Shadow t q z)
include h

public lemma mass_sum (p : i < q) : S q i t = priceSum q i t := by
  rw [S,rate_eq h p]
  ring

public theorem velocity_change (p : i < q) :
    D q i t * (W q i t + 3*S q i t*(1-v q i t)) =
      4*S q i t * prefixD q i t - weightedSum q i t := by
  rw [weight h p,← gain_eq h p]
  linear_combination acceleration_eq h p / 2

public lemma quadratic_step (p : i < q-1) :
    C q (i+1) t = C q i t +
      2*Records.reverse q t i*(4*S q i t * prefixD q i t - weightedSum q i t) := by
  rw [C,← velocity_change h (by omega),Records.reverse,D]
  have d := D_ne h (show i < q by omega)
  have e := mark_ne h p
  field_simp

public theorem quadratic (p : i < q) :
    C q i t = 4*S q i t^2 - 2*(reciprocalSum q i t*weightedSum q i t + mixed q i t) := by
  induction i with
  | zero => simp [C,S,reciprocalSum,mixed]
  | succ i ih =>
    have b : i < q := by omega
    rw [quadratic_step h (by omega),ih b,mass_sum h p,mass_sum h b]
    simp only [priceSum,weightedSum,mixed,reciprocalSum,Finset.sum_range_succ]
    rw [product_price]
    ring

public theorem curvature (p : i < q) :
    E q i t = 4*S q i t*H q i t - 8*(mark q i t-t)*S q i t^2 -
      weightedSum q i t / D q i t - 4*(mark q i t-t)*
        (reciprocalSum q i t*weightedSum q i t + mixed q i t) := by
  have e := velocity_change h p
  have d := D_ne h p
  rw [← gain_eq h p] at e
  rw [E,quadratic h p,H]
  field_simp
  linear_combination e

end Inverse

end
end MandelbrotArea.Rigidity.Segment
