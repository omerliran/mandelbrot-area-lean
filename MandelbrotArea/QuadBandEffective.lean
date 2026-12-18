module

public import MandelbrotArea.QuadBandCoordinate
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
# The two scales of the normalized germ with a bounded logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

namespace Effective

public lemma center (g : Chain c n b) (d : Punctures.Contacts.Deep c n 17)
    (p : 2*‖critical n c‖ ≤ ‖model n c‖) (k : ‖critical n c*mass b n‖ ≤ 1/2) :
    ‖model n c‖ ≤ ‖germ c n b 0‖ ∧ ‖germ c n b 0‖ ≤ 3*‖model n c‖ := by
  have t := g.constant_term (B:=16) (by norm_num) (by norm_num; exact d)
  have u : ‖2*critical n c^2 * mass b n‖ ≤ ‖model n c‖/2 := by
    rw [show 2*critical n c^2 * mass b n = 2*critical n c*(critical n c*mass b n) by ring,
      norm_mul,norm_mul,Complex.norm_two]
    linarith only [p,mul_le_mul_of_nonneg_left k (norm_nonneg (critical n c))]
  have a := norm_sub_norm_le (germ c n b 0) (2*model n c)
  have b₀ := norm_sub_norm_le (2*model n c) (germ c n b 0)
  rw [norm_sub_rev] at b₀
  rw [norm_mul,Complex.norm_two] at a b₀
  have v := norm_sub_le (germ c n b 0 + 2*critical n c^2 * mass b n - 2*model n c)
    (2*critical n c^2 * mass b n)
  rw [show germ c n b 0 + 2*critical n c^2 * mass b n - 2*model n c -
    2*critical n c^2 * mass b n = germ c n b 0 - 2*model n c by ring] at v
  constructor <;> linarith only [t,u,a,b₀,v]

public lemma factors (g : Chain c n b) (o : ‖c‖ ≤ 2) (q : 0 < n)
    (k : 1 ≤ K) (u : ‖model n c‖ ≤ K) (l : 1 ≤ K*‖model n c‖)
    (h : K ≤ R) (v : ‖mass b n‖ ≤ R) (d : Punctures.Contacts.Deep c n (6000*R)) :
    let a := germ c n b 0
    1 ≤ K*‖a‖ ∧ R*‖critical n c‖ ≤ 4 ∧ ∃ w : ℂ, (1-critical n c*mass b n)*w = a ∧
      1 ≤ 2*K*‖w‖ ∧ ‖w‖ ≤ 6*K ∧ ‖w^2/a‖ ≤ 12*K := by
  have p := one_pos.trans_le k
  have e := k.trans h
  have r := d 0 q
  rw [show critical 0 c = c by rfl] at r
  have t : 2*‖critical n c‖ ≤ ‖model n c‖ := by
    apply le_of_mul_le_mul_left _ p
    linarith only [r,o,l,mul_le_mul_of_nonneg_right h (norm_nonneg (critical n c))]
  have j : ‖critical n c*mass b n‖ ≤ 1/2 := by
    rw [norm_mul]
    linarith only [r,o,mul_le_mul_of_nonneg_left v (norm_nonneg (critical n c))]
  obtain ⟨x,y⟩ := center g (weaker d (by linarith only [e])) t j
  let a := germ c n b 0
  let D := 1-critical n c*mass b n
  have a₀ : 1 ≤ K*‖a‖ := l.trans (mul_le_mul_of_nonneg_left x p.le)
  have a₁ : ‖a‖ ≤ 3*K := y.trans (by linarith only [u])
  have a₂ : 0 < ‖a‖ := pos_of_mul_pos_right (one_pos.trans_le a₀) p.le
  have d₀ : 1/2 ≤ ‖D‖ := by
    have s := norm_sub_norm_le 1 (critical n c*mass b n)
    rw [norm_one] at s
    unfold D
    linarith only [s,j]
  have d₁ : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [j])
  have d₂ : 0 < ‖D‖ := lt_of_lt_of_le (by norm_num) d₀
  refine ⟨a₀,by linarith only [r,o],a/D,mul_div_cancel₀ _ (norm_pos_iff.mp d₂),?_,?_,?_⟩
  · rw [norm_div,← mul_div_assoc,le_div_iff₀ d₂]
    linarith only [d₁,a₀]
  · rw [norm_div,div_le_iff₀ d₂]
    linarith only [a₁,mul_le_mul_of_nonneg_left d₀ p.le]
  · change ‖(a/D)^2/a‖ ≤ _
    rw [show (a/D)^2/a = a/D^2 by
      have b' := norm_pos_iff.mp a₂
      have c' := norm_pos_iff.mp d₂
      field_simp,norm_div,norm_pow,div_le_iff₀ (by positivity)]
    linarith only [a₁,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) d₀ 2) p.le]

end Effective

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
