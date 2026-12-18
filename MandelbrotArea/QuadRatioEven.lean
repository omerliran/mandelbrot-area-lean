module

public import MandelbrotArea.QuadRatioView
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
# The even part of a signed inverse derivative sum on the return disk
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
namespace Ratio
open Punctures Prefix
open Pushforward (invDyn poles)

@[expose] public def atom (x y z : ℂ) := y/(z-x)

public lemma element (o : x ≠ 0) (l : 2*‖z‖ ≤ ‖x‖) (y : ℂ) :
    ‖symmetric (atom x y) z - atom x y 0‖ ≤ 2*‖y‖*‖z‖^2/‖x‖^3 := by
  obtain ⟨h,v⟩ := Weight.separation o l
  have w := norm_pos_iff.mp v
  have a : z-x ≠ 0 := sub_ne_zero.mpr fun e ↦ w (by rw [e,sub_self])
  have b : -z-x ≠ 0 := sub_ne_zero.mpr fun e ↦ w (by rw [← e,neg_sq,sub_self])
  have e : symmetric (atom x y) z - atom x y 0 = -y*z^2/(x*(x^2-z^2)) := by
    simp only [symmetric,atom,zero_sub]
    field_simp
    ring
  rw [e,norm_div,norm_mul,norm_neg,norm_pow,norm_mul]
  have p := norm_pos_iff.mpr o
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ‖y‖*‖z‖^2 by positivity)]

variable (g : Chain c n b) (l : i ≤ n)
include g l

public lemma piece (h : DeepLanding c n r ‖critical n c‖) (v : j < i)
    (a : 2*‖critical n c*z‖ ≤ ‖critical j c‖) :
    ‖critical n c‖^2*‖factor c i‖*
      ‖symmetric (atom (points c j) (invDyn c j)) (critical n c*z) -
        atom (points c j) (invDyn c j) 0‖ ≤
    16*‖model n c‖*‖z‖^2*Weight.term c n j := by
  have y := regular_point g.regular (v.le.trans l)
  have p := norm_pos_iff.mpr y
  have d := norm_pos_iff.mpr (regular_deriv g.regular (show j ≤ n+1 by omega))
  have t := norm_pos_iff.mpr (regular_deriv g.regular (Nat.le_succ n))
  apply (mul_le_mul_of_nonneg_left (element y a (invDyn c j)) (by positivity :
    0 ≤ ‖critical n c‖^2*‖factor c i‖)).trans
  simp only [Weight.term,dyn_succ,model,norm_mul,Complex.norm_two,invDyn,norm_inv]
  have f : r*‖factor c i‖ ≤ 4 := Prefix.last g h l
  have m := h.radius
  rw [← h.size]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg ‖z‖)]

public lemma even (p : 1 ≤ R) (d : Contacts.Deep c n (6000*R)) (w : z ∈ ball (0:ℂ) R) :
    ‖symmetric (part c n i) z - part c n i 0‖ ≤
      16*‖model n c‖*‖z‖^2*Weight.energy c n := by
  obtain ⟨r,t⟩ := chart (regular_point g.regular le_rfl) (K:=1) le_rfl
    (weaker d (by linarith))
  rw [one_mul] at t
  have e : symmetric (part c n i) z - part c n i 0 =
      critical n c^2 * factor c i * ∑ j ∈ Finset.range i,
        (symmetric (atom (points c j) (invDyn c j)) (critical n c*z) -
          atom (points c j) (invDyn c j) 0) := by
    simp only [symmetric,part,poles,atom,mul_zero,mul_neg,
      Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [e,norm_mul,norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_sum c l) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j m
  have q := Finset.mem_range.mp m
  exact piece g l t q (Prefix.spread p d w (q.trans_le l))

end Ratio

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
