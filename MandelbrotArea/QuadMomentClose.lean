module

public import MandelbrotArea.QuadWindowIsolate
public import MandelbrotArea.CubicLocation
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
# The terminal derivative and the unweighted sum detect the return depth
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
variable {β γ L : ℝ} {k : ℕ}
public lemma close (s : c ∉ attracting) (h : Near c n n k) :
    ‖dyn c k‖ ≤ 8*‖dyn c n‖ := by
  have p := no_short_of_out s n
  by_cases w : critical k c = critical n c
  · linarith only [equal_segment p h.1 w,norm_nonneg (dyn c n)]
  have d := dist_pos.mpr w
  apply le_of_mul_le_mul_left _ d
  have u := segment_bound p h.1 d (fun j l ↦ h.2 j (by omega))
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  linarith only [u,mul_nonneg d.le (norm_nonneg (dyn c n))]

public lemma lower (s : c ∉ attracting) (h : Near c n n k) (p : 0 < L)
    (q : ‖critical k c‖ ≤ L*‖critical n c‖) :
    1 ≤ 8*L^3*‖dyn c (n+1)‖*Weight.energy c n := by
  have b := norm_pos_iff.mpr (regular_point (no_short_of_out s (n+1)).nonzero h.1.le)
  have u := norm_pos_iff.mpr (regular_point (no_short_of_out s (n+1)).nonzero le_rfl)
  have y := norm_pos_iff.mpr (no_short_of_out s k).nonzero
  have f : Weight.term c n k ≤ Weight.energy c n :=
    Finset.single_le_sum (f:=Weight.term c n)
      (fun j _ ↦ by unfold Weight.term; positivity) (Finset.mem_range.mpr h.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity))
  rw [Weight.term,dyn_succ,dyn_succ,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  field_simp
  linarith only [mul_le_mul (pow_le_pow_left₀ b.le q 3) (close s h) y.le
    (show 0 ≤ (L*‖critical n c‖)^3 by positivity)]

public theorem deep (s : c ∉ attracting) (p : 0 < L)
    (h : 8*(L+2)^3*‖dyn c (n+1)‖*Weight.energy c n < 1) :
    Contacts.Deep c n L := by
  intro i l
  obtain ⟨k,b⟩ := nearest c n (by omega : 0 < n)
  by_contra! u
  apply h.not_ge
  apply lower s b (by positivity)
  have q := norm_sub_norm_le (critical k c) (critical n c)
  have t := b.2 i l
  rw [dist_eq_norm,dist_eq_norm] at t
  linarith only [q,t,norm_sub_le (critical i c) (critical n c),u]

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
