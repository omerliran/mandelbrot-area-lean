module

public import MandelbrotArea.MotionPair
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform estimates at a prescribed separation scale

Use a relative comparison for every pair separated at the working
scale. A fixed point at one handles individual points near zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Frame
variable (h : Frame S b R)
include h

public lemma ordered (p : 0 < R) (w : dist x b ≤ R*step m)
    (y : Y ∈ S) (z : Z ∈ S) (k : ‖Z b‖ ≤ ‖Y b‖)
    (u : ‖Y b‖ ≤ 5*scale m) (l : 1 ≤ 1000*scale m*‖Y b-Z b‖) :
    10000*‖(Y x-Z x)-(Y b-Z b)‖ ≤ ‖Y b-Z b‖ := by
  have a := scale_one m
  have o := scale_pos m
  have d : Y b ≠ Z b := by intro e; norm_num [e] at l
  have t : 0 < ‖Y b‖ := by linarith [norm_sub_le (Y b) (Z b),norm_sub_pos_iff.mpr d]
  have f : ‖Y b-Z b‖ ≤ 2*‖Y b‖ := by linarith [norm_sub_le (Y b) (Z b)]
  have g := h.move p w y (by
    linarith only [l,mul_le_mul_of_nonneg_left f o.le,
      mul_le_mul_of_nonneg_right (show scale m ≤ scale m^2 by nlinarith) t.le])
    (by nlinarith)
  by_cases e : Z = 0
  · simp only [e,Pi.zero_apply,sub_zero]
    linarith only [g,norm_nonneg (Y x-Y b)]
  have r : Y ≠ 0 := fun i ↦ (norm_pos_iff.mp t) (congrFun i b)
  have q := relative_small p w (h.ratio y z r e (fun i ↦ d (congrFun i b)))
    (by rw [norm_div,← mul_div_assoc,le_div_iff₀ t]
        linarith only [u,mul_le_mul_of_nonneg_left l o.le,o])
    (by rw [norm_div,div_le_iff₀ t]
        linarith only [f,mul_le_mul_of_nonneg_right (show 1 ≤ scale m^2 from one_le_pow₀ a) t.le,t])
  have j := multiply g q
  have v : x ∈ ball b R := mem_ball.mpr
    (w.trans_lt (mul_lt_of_lt_one_right p (by linarith only [step_small m])))
  rwa [div_mul_cancel₀ _ (h.distinct y h.zero r _ v),
    div_mul_cancel₀ _ (norm_pos_iff.mp t)] at j

public lemma separated (p : 0 < R) (w : dist x b ≤ R*step m)
    (y : Y ∈ S) (z : Z ∈ S) (u : ‖Y b‖ ≤ 5*scale m) (v : ‖Z b‖ ≤ 5*scale m)
    (l : 1 ≤ 1000*scale m*‖Y b-Z b‖) :
    10000*‖(Y x-Z x)-(Y b-Z b)‖ ≤ ‖Y b-Z b‖ := by
  rcases le_total (‖Z b‖) (‖Y b‖) with k|k
  · exact h.ordered p w y z k u l
  rw [show (Y x-Z x)-(Y b-Z b) = -((Z x-Y x)-(Z b-Y b)) by ring,norm_neg,
    norm_sub_rev (Y b)]
  exact h.ordered p w z y k v (by rwa [norm_sub_rev])

public lemma shift (p : 0 < R) (w : dist x b ≤ R*step m)
    (y : Y ∈ S) (u : ‖Y b‖ ≤ 4*scale m) :
    1000*‖Y x-Y b‖ ≤ scale m := by
  have k := scale_one m
  by_cases t : 1 ≤ 1000*scale m*‖Y b‖
  · have v := h.separated p w y h.zero (by linarith) (by simp; linarith)
      (by simpa using t)
    simp only [Pi.zero_apply,sub_zero] at v
    linarith only [v,u,k]
  have q := norm_sub_norm_le (1:ℂ) (Y b)
  rw [norm_one,norm_sub_rev] at q
  have v := h.separated p w y h.one (by linarith) (by simp; linarith)
    (by rw [Pi.one_apply]; linarith only [t,k,mul_le_mul_of_nonneg_left q (scale_pos m).le])
  simp only [Pi.one_apply,sub_sub_sub_cancel_right] at v
  have r := norm_sub_le (Y b) (1:ℂ)
  rw [norm_one] at r
  linarith only [v,r,k,u]

end Frame

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
