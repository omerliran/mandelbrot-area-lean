module

public import MandelbrotArea.QuadPrefixStretch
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
# All earlier residue chains on the final scale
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
@[expose] public def scaled (c : ℂ) (n i : ℕ) (b : ℕ → ℂ) (z : ℂ) :=
  critical n c ^ 2 * background c i b (critical n c * z)

variable (g : Chain c n b) (h : DeepLanding c n r ‖critical n c‖) (l : i ≤ n)
include g h l

public lemma last : r * ‖dyn c i / critical i c‖ ≤ 4 := by
  have a := norm_pos_iff.mpr (regular_point g.regular l)
  rw [norm_div,← mul_div_assoc,div_le_iff₀ a]
  rcases l.eq_or_lt with e|e
  · rw [e,h.size]
    linarith only [h.width]
  exact Weight.distance h e

public lemma residue (v : Chain c i b') (q : j ≤ i) :
    r * ‖dyn c j‖ * ‖b' j‖ ≤ 10 := by
  have e : dyn c j * b' j = dyn c i/critical i c + bend c i - bend c j := by
    rw [← v.first,← v.partial_sum q,add_sub_cancel_right]
  rw [mul_assoc,← norm_mul,e]
  have a := (norm_sub_le (dyn c i/critical i c+bend c i) (bend c j)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith only [last g h l,Weight.curvature g h (q.trans l),Weight.curvature g h l,
    mul_le_mul_of_nonneg_left a h.radius.le]

public lemma center (v : Chain c i b') :
    ‖corrected (critical n c) (mass b' i) (scaled c n i b')‖ ≤ 20*‖model n c‖ := by
  have e := residue g h l v (Nat.zero_le i)
  rw [show dyn c 0 = 1 by rfl,norm_one,mul_one] at e
  rw [corrected,scaled,mul_zero,v.origin,
    show critical n c ^ 2 * (2*(b' 0-mass b' i)) + 2*critical n c ^ 2*mass b' i =
      2*critical n c^2*b' 0 by ring,norm_mul,norm_mul,Complex.norm_two,norm_pow,
    model,norm_mul,← h.size]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg ‖dyn c n‖),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e h.radius.le) (sq_nonneg ‖dyn c n‖)]

public lemma one (v : Chain c i b') (q : j < i)
    (e : 2*‖critical n c*z‖ ≤ ‖critical j c‖) :
    ‖critical n c‖^2 *
      ‖symmetric (pole (critical j c) (b' j)) (critical n c*z) - pole (critical j c) (b' j) 0‖ ≤
    448*‖model n c‖*‖z‖^2 * Weight.term c n j := by
  have a := regular_point v.regular q.le
  have p := norm_pos_iff.mpr a
  have e' := norm_pos_iff.mpr (regular_deriv v.regular (show j ≤ i+1 by omega))
  apply (mul_le_mul_of_nonneg_left (Weight.atom_even a e (b' j)) (sq_nonneg ‖critical n c‖)).trans
  simp only [Weight.term,dyn_succ,model,norm_mul,Complex.norm_two]
  have o : (1 + ‖b' j‖*‖critical j c‖) * (r*‖dyn c j‖) ≤ 14*‖critical j c‖ := by
    linarith only [Weight.distance h (q.trans_le l),
      mul_le_mul_of_nonneg_right (residue g h l v q.le) p.le]
  have m := h.radius
  have d := norm_pos_iff.mpr (regular_deriv g.regular (Nat.le_succ n))
  have u := h.width
  rw [← h.size]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right o (sq_nonneg ‖z‖)]

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
