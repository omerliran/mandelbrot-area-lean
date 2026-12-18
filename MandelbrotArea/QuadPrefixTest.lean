module

public import MandelbrotArea.QuadPrefixEven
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
# Testing the derivative of an earlier rescaled return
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
namespace Prefix
open Punctures
public lemma view (g : Chain c i b') (q : Tube c n ‖critical n c‖ A (6*R*‖critical n c‖))
    (l : i ≤ n) (s : Contacts.Deep c n R) :
    View (critical n c) (mass b' i) (adjusted c i ‖critical n c‖ b')
      (scaled c n i b') 1 (critical n c / critical i c) R := by
  have p := q.pos
  have j := norm_pos_iff.mp p
  refine ⟨analytic l s j,?_⟩
  intro z hz
  have v := mul_lt_mul_of_pos_left hz.1 p
  have w := mul_lt_mul_of_pos_left hz.2 p
  rw [q.outside_to l (by rw [norm_mul]; linarith only [v]) (by
    rw [norm_mul]
    linarith only [w,mul_nonneg p.le (norm_nonneg z)]),form,scaled,g.last]
  have t := norm_pos_iff.mp (one_pos.trans hz.1)
  field_simp

public theorem partner (g : Chain c n b) (v : Chain c i b') (l : i < n)
    (k : Scale c n ‖critical n c‖ K) (a : K ≤ R)
    (h : Contacts.Deep c n (6000*R)) (w : Weight.energy c n ≤ 1) :
    Partner c n (mass b' i) R (448*K) (66*π*stretch c n i) := by
  obtain ⟨D,q⟩ := tube g k a h
  have p := k.one.trans a
  have m := regular_point g.regular le_rfl
  obtain ⟨r,y⟩ := chart m (K:=1) le_rfl (weaker h (by linarith only [p]))
  rw [one_mul] at y
  have e := weaker h (show 40 ≤ 6000*R by linarith only [p])
  refine ⟨_,_,_,_,budget v q l e w,view v q l.le (weaker h (by linarith only [p])),
    by rw [norm_one]; linarith only [k.one],?_,?_,?_⟩
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (regular_point v.regular le_rfl))]
    linarith only [e i l,mul_le_mul_of_nonneg_right k.one (norm_nonneg (critical i c)),
      norm_nonneg (critical n c)]
  · exact (center g y l.le v).trans (by linarith only [k.upper,k.one])
  intro z t
  exact (even g v l.le p h t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left k.upper (by norm_num)) (sq_nonneg _)) (Weight.nonnegative _ _))

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
