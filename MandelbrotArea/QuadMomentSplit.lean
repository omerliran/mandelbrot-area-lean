module

public import MandelbrotArea.QuadMomentClose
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
# Interpolating the unweighted sum with the reciprocal derivatives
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
public lemma term_eq (s : c ∉ attracting) (l : i < n) :
    Weight.term c n i = Real.exp (-2*stretch c n i)*‖dyn c (i+1)‖⁻¹ := by
  have a := norm_pos_iff.mpr (regular_point (no_short_of_out s (n+1)).nonzero l.le)
  have b := norm_pos_iff.mpr (regular_point (no_short_of_out s (n+1)).nonzero le_rfl)
  rw [Weight.term,show -2*stretch c n i = -(stretch c n i+stretch c n i) by ring,
    Real.exp_neg,Real.exp_add,stretch,Real.exp_log (div_pos a b),← pow_two,← inv_pow,
    inv_div,div_eq_mul_inv _ ‖dyn c (i+1)‖]

public lemma split (x : ℝ) (p : 0 ≤ α) (v : α ≤ 2) (e : α*t = X) (u : (2-α)*t = Y) :
    Real.exp (α*x)*Real.exp (-2*x) ≤
      Real.exp X*Real.exp (-2*x)+Real.exp (-Y) := by
  rw [← Real.exp_add,← Real.exp_add]
  rcases le_total x t with l|l
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
      (by linarith only [e,mul_le_mul_of_nonneg_left l p])) (Real.exp_pos _).le
  exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr
    (by linarith only [u,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr v)]))

public theorem interpolate (s : c ∉ attracting) (p : 0 ≤ α) (v : α ≤ 2)
    (e : α*t = X) (u : (2-α)*t = Y) :
    reserve c n α ≤ Real.exp X*Weight.energy c n + Real.exp (-Y)*weights c n := by
  have f : ∑ i ∈ Finset.range n, ‖dyn c (i+1)‖⁻¹ ≤ weights c n := by
    rw [weights,Finset.sum_range_succ']
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left f (Real.exp_pos _).le))
  rw [reserve,Weight.energy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i l
  rw [term_eq s (Finset.mem_range.mp l),← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (split _ p v e u) (by positivity)

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
