module

public import MandelbrotArea.QuadMomentSlack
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
# The energy alone supplies exponential depth on the required scale
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Moment
variable {β γ L Y : ℝ} {k : ℕ}
public lemma cube {P Q : ℝ} (a : 1 ≤ A) (p : 0 ≤ P) (q : 216*A+6*P ≤ Q)
    (x : 3 ≤ X) :
    8*(Real.exp (2*P*X)+2)^3*A < Real.exp (Q*X) := by
  have v := one_pos.trans_le a
  have u : 0 < X := by linarith only [x]
  have f : 1 ≤ Real.exp (2*P*X) := Real.one_le_exp (by positivity)
  have b : Real.exp (2*P*X)+2 ≤ 3*Real.exp (2*P*X) := by linarith only [f]
  have h : 216*A < Real.exp ((Q-6*P)*X) := by
    linarith only [le_mul_of_one_le_right
      (show 0 ≤ Q-6*P by linarith only [q,v]) (show 1 ≤ X by linarith only [x]),q,
      Real.add_one_le_exp ((Q-6*P)*X)]
  calc
    _ ≤ 216*A*Real.exp (2*P*X)^3 := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 3) v.le]
    _ < Real.exp ((Q-6*P)*X)*Real.exp (2*P*X)^3 := mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      push_cast
      ring

public lemma exp_depth {P Q : ℝ} (s : c ∉ attracting) (a : 1 ≤ A)
    (p : 0 ≤ P) (q : 216*A+6*P ≤ Q) (x : 3 ≤ X) (v : ‖dyn c (n+1)‖ ≤ A)
    (h : Real.exp (Q*X)*Weight.energy c n ≤ 1) :
    Contacts.Deep c n (Real.exp (2*P*X)) := by
  apply deep s (Real.exp_pos _)
  have e := Weight.nonnegative c n
  have l := (mul_le_mul_of_nonneg_left v
    (show 0 ≤ 8*(Real.exp (2*P*X)+2)^3 by positivity)).trans_lt (cube a p q x)
  rcases e.eq_or_lt with m|m
  · rw [← m,mul_zero]
    exact zero_lt_one
  exact (mul_lt_mul_of_pos_right l m).trans_le h

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
