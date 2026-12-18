module

public import MandelbrotArea.QuadBandGrowth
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
# Domains for the change of coordinates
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

public lemma regular_zone (p : 0 < t) (d : AnalyticOnNhd ℂ H (closedBall 0 T)) (a : ℂ) :
    IntegrableOn (Cutoff.loss (normal a H)) (zone t T) := by
  let S := closedBall (0:ℂ) T \ ball 0 t
  have o (z : ℂ) (m : z ∈ S) : z ≠ 0 := fun e ↦ m.2 (by rw [e]; exact mem_ball_self p)
  have y : ContinuousOn (normal a H) S := by
    unfold normal
    exact ((continuousOn_const.div (by fun_prop) (fun z m ↦ pow_ne_zero _ (o z m))).add
      (continuousOn_const.div continuousOn_id o)).add (d.continuousOn.mono sdiff_subset)
  have u := y.comp continuous_neg.continuousOn (show MapsTo Neg.neg S S from
    fun z m ↦ by simpa [S] using m)
  have b : ContinuousOn (Cutoff.loss (normal a H)) S :=
    (y.norm.add u.norm).sub (y.add u).norm
  refine (b.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set ?_
  exact fun z m ↦ ⟨mem_closedBall_zero_iff.mpr m.2.le,fun v ↦ m.1.not_ge (mem_ball_zero_iff.mp v).le⟩

public lemma preimage (p : a ≠ 0) (v : z ∈ ball (0:ℂ) (‖a‖*R)) :
    z/a ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff,norm_div,div_lt_iff₀ (norm_pos_iff.mpr p),mul_comm]
  exact mem_ball_zero_iff.mp v

public lemma inclusion (x : 0 < ‖u‖) (v : 0 < ‖a‖) (p : ‖a‖ ≤ t)
    (l : T < ‖a‖*R) (q : R*‖u‖ ≤ 4)
    (h : z ∈ zone (‖u/a‖*t) (‖u/a‖*T)) :
    ‖u‖ < ‖z‖ ∧ ‖z‖ < 3000*R*‖u‖ ∧ ‖z‖ < 4 := by
  obtain ⟨h₁,h₂⟩ := h
  rw [norm_div] at h₁ h₂
  have k : ‖u‖ < ‖z‖ := by
    apply lt_of_le_of_lt _ h₁
    rw [div_mul_eq_mul_div,le_div_iff₀ v]
    exact mul_le_mul_of_nonneg_left p x.le
  have b : ‖z‖ < R*‖u‖ := by
    apply h₂.trans
    rw [div_mul_eq_mul_div,div_lt_iff₀ v]
    linarith only [mul_lt_mul_of_pos_left l x]
  exact ⟨k,by linarith only [b,norm_nonneg z],b.trans_le q⟩

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
