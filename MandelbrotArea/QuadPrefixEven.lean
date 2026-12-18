module

public import MandelbrotArea.QuadPrefixBend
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
# Uniform second-order variation of every earlier transfer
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
public lemma term_sum (c : ℂ) (l : i ≤ n) :
    (∑ j ∈ Finset.range i, Weight.term c n j) ≤ Weight.energy c n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun _ _ _ ↦ by unfold Weight.term; positivity)

public lemma spread (p : 1 ≤ R) (h : Contacts.Deep c n (6000*R))
    (m : z ∈ ball (0:ℂ) R) (q : j < n) :
    2*‖critical n c*z‖ ≤ ‖critical j c‖ := by
  rw [norm_mul]
  linarith only [h j q,mul_le_mul_of_nonneg_left
    (mem_ball_zero_iff.mp m).le (norm_nonneg (critical n c)),
    mul_le_mul_of_nonneg_right p (norm_nonneg (critical n c)),norm_nonneg (critical n c)]

public theorem even (g : Chain c n b) (v : Chain c i b') (l : i ≤ n) (p : 1 ≤ R)
    (h : Contacts.Deep c n (6000*R)) (w : z ∈ ball (0:ℂ) R) :
    ‖symmetric (scaled c n i b') z - scaled c n i b' 0‖ ≤
      448*‖model n c‖*‖z‖^2*Weight.energy c n := by
  obtain ⟨r,t⟩ := chart (regular_point g.regular le_rfl) (K:=1) le_rfl
    (weaker h (by linarith))
  rw [one_mul] at t
  have e : symmetric (scaled c n i b') z - scaled c n i b' 0 =
      critical n c^2 * ∑ j ∈ Finset.range i,
        (symmetric (pole (critical j c) (b' j)) (critical n c*z) - pole (critical j c) (b' j) 0) := by
    simp only [symmetric,scaled,background,differential,mul_zero,mul_neg,
      Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [e,norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_sum c l) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j m
  have q := Finset.mem_range.mp m
  exact one g t l v q (spread p h w (q.trans_le l))

public lemma analytic (l : i ≤ n) (h : Contacts.Deep c n R) (o : critical n c ≠ 0) :
    AnalyticOnNhd ℂ (scaled c n i b') (ball 0 R) := by
  intro z t
  have e : critical n c*z ∈ ball (0:ℂ) (R*‖critical n c‖) := by
    rw [mem_ball_zero_iff,norm_mul,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp t) (norm_pos_iff.mpr o)
  have d := holomorphic (b:=b') (n:=i) (fun j q ↦ h j (q.trans_le l)) _ e
  exact analyticAt_const.mul (d.comp (analyticAt_const.mul analyticAt_id))

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
