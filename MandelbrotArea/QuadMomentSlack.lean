module

public import MandelbrotArea.QuadMomentReturn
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
# A square-root logarithmic slack in the energy controls the variable moment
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
public theorem slack {P Q : ℝ} (s : c ∉ attracting) (p : 0 ≤ P)
    (q : 4*P+7 ≤ Q) (x : 3 ≤ X) (t : weights c n ≤ Real.exp (X^2))
    (h : Real.exp (Q*X)*Weight.energy c n ≤ 1) :
    Real.exp (P*X)*reserve c n (3*(1/X)) ≤ 1 := by
  have u : 0 < X := by linarith only [x]
  have a : 3*(1/X) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ u]; linarith only [x]
  let r := (P+2)*X^2
  have y : 3*(1/X)*r = 3*(P+2)*X := by unfold r; field_simp
  have v := interpolate (n:=n) s (by positivity : 0 ≤ 3*(1/X))
    (by linarith only [a]) y rfl
  apply (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le).trans
  rw [mul_add]
  have b : 2*Real.exp (-X) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp X,x]
  rw [two_mul] at b
  apply le_trans _ b
  apply add_le_add
  · rw [← mul_assoc,← Real.exp_add]
    apply le_trans _ (show Real.exp (-X)*(Real.exp (Q*X)*Weight.energy c n)
        ≤ Real.exp (-X) from mul_le_of_le_one_right (Real.exp_pos _).le h)
    rw [← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_right q u.le])) (Weight.nonnegative _ _)
  rw [← mul_assoc,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_left t (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have g : 0 ≤ r := by unfold r; positivity
  have l := mul_le_mul_of_nonneg_right a g
  have d : X ≤ X^2 := by nlinarith only [x]
  have e := mul_le_mul_of_nonneg_left d p
  unfold r at *
  linarith only [l,e,d]

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
