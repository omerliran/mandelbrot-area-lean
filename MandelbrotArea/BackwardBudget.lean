module

public import MandelbrotArea.DiskSegment
public import MandelbrotArea.OmittedGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A radius schedule allowing the length of an inverse branch to double
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

@[expose] public def fraction (a : ℝ) := a^2/(a+2)^2

public lemma fraction_range (p : 2 ≤ a) :
    0 < fraction a ∧ fraction a < 1 := by
  have h : 0 < a := by linarith
  exact ⟨by unfold fraction; positivity,
    (div_lt_one (by positivity : 0 < (a+2)^2)).mpr (by nlinarith)⟩

public lemma fraction_stretch (p : 2 ≤ a) : stretch (fraction a) ≤ 3*a^2/4 := by
  have h : 0 < a := by linarith
  have k : 0 < 1-fraction a := sub_pos.mpr (fraction_range p).2
  have e : (1+fraction a)/(1-fraction a) = (a^2+2*a+2)/(2*(a+1)) := by
    rw [div_eq_div_iff k.ne' (by positivity)]
    unfold fraction
    field_simp
    ring
  rw [stretch,e]
  have t : (a^2+2*a+2)/(2*(a+1)) ≤ 5*a/6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ 2*a+3 by positivity)]
  exact (pow_le_pow_left₀ (by positivity) t 2).trans (by nlinarith [sq_nonneg a])

public lemma fraction_small (p : 2 ≤ a) (h : 0 < R) :
    (1+stretch (fraction a))*(3*R/2)^2 < (a^2*R)^2 := by
  have e : (1+stretch (fraction a))*(3/2:ℝ)^2 < (a^2)^2 := by
    have t : 4 ≤ a^2 := by nlinarith
    nlinarith only [fraction_stretch p,t,sq_nonneg (a^2-4)]
  convert mul_lt_mul_of_pos_right e (sq_pos_of_pos h) using 1 <;> ring

public lemma fraction_post (p : 2 ≤ a) (h : 0 < R) (v : ‖x‖ < fraction a)
    (k : ‖y‖ < 4*R/3) : stretch ‖x‖ * ‖y‖ < a^2*R := by
  have t := stretch_mono (norm_nonneg _) v.le (fraction_range p).2
  have u := stretch_pos (norm_nonneg _) (v.trans (fraction_range p).2)
  refine (mul_lt_mul_of_pos_left k u).trans_le ?_
  convert mul_le_mul_of_nonneg_right (t.trans (fraction_stretch p))
    (show 0 ≤ 4*R/3 by positivity) using 1
  ring

@[expose] public def scale (r : ℝ) (l : ℕ) : ℝ := r / (2*((l:ℝ)+1))^2

public lemma scale_pos (p : 0 < r) (l : ℕ) : 0 < scale r l := by
  unfold scale
  positivity

public lemma scale_mul (r : ℝ) (l : ℕ) : (2*((l:ℝ)+1))^2*scale r l = r :=
  mul_div_cancel₀ _ (by positivity)

public lemma scale_step (r : ℝ) (l : ℕ) :
    scale r (l+1) = scale r l * fraction (2*((l:ℝ)+1)) := by
  unfold scale fraction
  push_cast
  field_simp

public lemma scale_le (p : 0 < r) (l : ℕ) : scale r (l+1) ≤ scale r l := by
  rw [scale_step]
  exact mul_le_of_le_one_right (scale_pos p _).le (fraction_range (by linarith)).2.le

end
end MandelbrotArea.Periods.Backward
