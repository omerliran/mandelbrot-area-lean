module

public import MandelbrotArea.QuadRatioOrbit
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
# Local analytic form of an earlier endpoint comparison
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
open Pushforward (invDyn poles signed)

@[expose] public def part (c : ℂ) (n i : ℕ) (z : ℂ) :=
  critical n c^2 * (factor c i * poles i (points c) (invDyn c) (critical n c*z))

variable (g : Chain c n b) (l : i ≤ n)
include g l

public lemma budget (a : Contacts.Deep c n 40) (v : i < n) :
    Budget c (velocity c i - velocity c n) (fun z ↦ field c i z - field c n z)
      (66*π*stretch c n i) := by
  have p := regular_point g.regular l
  have q := regular_point g.regular le_rfl
  refine ⟨(field_integrable _ _).sub (field_integrable _ _),
    fun z ↦ drop (critical i c) z - drop (critical n c) z,
    (integrable _ _).sub (integrable _ _),?_,cost p q (a i v)⟩
  filter_upwards [send g l,send g le_rfl] with z u w
  linear_combination u-w

public lemma analytic (d : Contacts.Deep c n R) : AnalyticOnNhd ℂ (part c n i) (ball 0 R) := by
  intro z t
  have o := norm_pos_iff.mpr (regular_point g.regular le_rfl)
  have a : ‖critical n c*z‖ < R * ‖critical n c‖ := by
    rw [norm_mul,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp t) o
  unfold part poles
  apply AnalyticAt.mul analyticAt_const
  apply AnalyticAt.mul analyticAt_const
  refine Finset.analyticAt_fun_sum
    (f:=fun j z ↦ invDyn c j / (critical n c*z - points c j)) (Finset.range i) ?_
  intro j m
  have e := a.trans_le (d j ((Finset.mem_range.mp m).trans_le l))
  exact analyticAt_const.div ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
    (sub_ne_zero.mpr fun r ↦ e.ne (congrArg norm r))

public lemma view (d : Contacts.Deep c n R) :
    View (critical n c) (velocity c i) (field c i) (part c n i) 0
      (critical n c/critical i c) R := by
  have p := regular_point g.regular le_rfl
  refine ⟨analytic g l d,?_⟩
  intro z t
  have b := norm_pos_iff.mp (one_pos.trans t.1)
  rw [field,part,mul_zero,zero_div,zero_add]
  field_simp; ring

public lemma value :
    corrected (critical n c) (velocity c i) (part c n i) = 2*critical n c^2*factor c i := by
  have u (j) (w : j ∈ Finset.range i) :
      invDyn c j / (0-points c j) = -2*invDyn c (j+1) := by
    have e := Finset.mem_range.mp w
    have a := regular_point g.regular (e.le.trans l)
    rw [(orbit g l).slope j e,points]
    field_simp; ring
  have s : poles i (points c) (invDyn c) 0 = -2*(signed i (invDyn c) - 1) := by
    rw [poles,Finset.sum_congr rfl u,← Finset.mul_sum,signed,Finset.sum_range_succ',
      (orbit g l).start,add_sub_cancel_right]
  rw [corrected,part,mul_zero,s,sum g l,velocity,factor]
  have v := regular_deriv g.regular (show i ≤ n+1 by omega)
  field_simp; ring

public lemma center (h : DeepLanding c n r ‖critical n c‖) :
    ‖corrected (critical n c) (velocity c i) (part c n i)‖ ≤ 8*‖model n c‖ := by
  rw [value g l,norm_mul,norm_mul,Complex.norm_two,norm_pow,model,norm_mul,← h.size]
  have y : r*‖factor c i‖ ≤ 4 := Prefix.last g h l
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y h.radius.le)
    (sq_nonneg ‖dyn c n‖)]

end Ratio

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
