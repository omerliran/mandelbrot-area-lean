module

public import MandelbrotArea.QuadLiftExtend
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
# The region where the normalized parameter avoids zero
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
@[expose] public def change (c : ℂ) (n : ℕ) (a : ℂ) :=
  model n a / model n c - 1

public lemma analytic (c : ℂ) (n : ℕ) : AnalyticOnNhd ℂ (change c n) univ :=
  fun x _ ↦ (model_analytic n x).div_const.sub analyticAt_const

public lemma change_zero (p : Scale c n ‖critical n c‖ K) : change c n c = 0 := by
  obtain ⟨b,g⟩ := Prefix.chain p
  rw [change,div_self g.model_ne,sub_self]

public lemma factor (p : Scale c n ‖critical n c‖ K) (a : ℂ) :
    model n a = (1+change c n a)*model n c := by
  obtain ⟨b,g⟩ := Prefix.chain p
  rw [change,add_sub_cancel,div_mul_cancel₀ _ g.model_ne]

public lemma scale (h : Scale c n ‖critical n c‖ A) (t : ρ < 1)
    (k₀ : 2*A ≤ K) (k₁ : A ≤ K*(1-ρ)) (m : ‖change c n a‖ ≤ ρ) :
    Scale a n ‖critical n a‖ K := by
  have y := h.one
  have v : 1 ≤ K := by linarith only [y,k₀]
  have k := one_pos.trans_le v
  have l : 1-ρ ≤ ‖1+change c n a‖ := by
    have w := norm_sub_norm_le 1 (-change c n a)
    rw [sub_neg_eq_add,norm_neg,norm_one] at w
    linarith only [w,m]
  have u : ‖1+change c n a‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith only [m,t])
  constructor
  · exact v
  · rfl
  · rw [factor h,norm_mul]
    exact (mul_le_mul u h.upper (norm_nonneg _) (by norm_num)).trans k₀
  · rw [factor h,norm_mul,← mul_assoc]
    exact h.lower.trans (mul_le_mul_of_nonneg_right
      (k₁.trans (mul_le_mul_of_nonneg_left l k.le)) (norm_nonneg _))

public lemma state_ne (h : Scale c n r K) (l : i ≤ n) : model i c ≠ 0 := by
  obtain ⟨b,g⟩ := Prefix.chain h
  exact mul_ne_zero (regular_deriv g.regular (Nat.le.step l)) (regular_point g.regular l)

public lemma state_regular (h : Scale c n r K) (l : i ≤ n) : critical i c ≠ 0 := by
  obtain ⟨b,g⟩ := Prefix.chain h
  exact regular_point g.regular l

public lemma param_bound (o : 0 < n) (d : Contacts.Deep c n 2) : ‖c‖ ≤ 2 := by
  by_contra! p
  have x (j : ℕ) : ‖c‖ ≤ ‖critical j c‖ := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have e := norm_sub_norm_le (critical j c ^ 2) (-c)
      rw [sub_neg_eq_add,norm_neg,norm_pow] at e
      change ‖c‖ ≤ ‖critical j c^2 + c‖
      nlinarith only [p,ih,e]
  have y := d 0 o
  rw [show critical 0 c = c by rfl] at y
  linarith only [p,x n,y]

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
