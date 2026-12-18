module

public import MandelbrotArea.RootComparison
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
# A scale dependent step for two omitted values

A function omitting zero and one changes by a small relative amount
on the inverse logarithmic scale. The subsequent argument needs the
sum of these step sizes to be infinite.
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

@[expose] public def scale (m : ℕ) := (2:ℝ)^m
@[expose] public def step (m : ℕ) := 1 / (100000000000000000000 * ((m:ℝ)+1))

public lemma scale_one (m : ℕ) : 1 ≤ scale m := one_le_pow₀ (by norm_num)
public lemma scale_pos (m : ℕ) : 0 < scale m := one_pos.trans_le (scale_one m)

public lemma scale_succ (m : ℕ) : scale (m+1) = 2*scale m := pow_succ' _ _

public lemma step_pos (m : ℕ) : 0 < step m := by unfold step; positivity
public lemma step_small (m : ℕ) : step m < 1/100000000 := by
  unfold step
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) m])

public structure Omits (f : ℂ → ℂ) (b : ℂ) (R : ℝ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball b R)
  nz : ∀ t ∈ ball b R, f t ≠ 0
  ne : ∀ t ∈ ball b R, f t ≠ 1

public lemma log_scale (p : 0 < B) (y : 1 ≤ 10000 * scale m ^ 2 * B)
    (u : B ≤ 10000 * scale m ^ 2) :
    |Real.log B|+12 ≤ 20000*((m:ℝ)+1) := by
  have e : Real.log (10000 * scale m ^ 2) + 12 ≤ 20000*((m:ℝ)+1) := by
    have t := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) m)
    unfold scale
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),
      Nat.cast_nonneg (α:=ℝ) m]
  apply le_trans _ e
  apply add_le_add_left
  rw [abs_le]
  constructor
  · rw [neg_le,← Real.log_inv]
    exact Real.log_le_log (by positivity) ((inv_le_iff_one_le_mul₀ p).mpr (by
      linarith only [y]))
  exact Real.log_le_log p u

public lemma relative_small (p : 0 < R) (w : dist x b ≤ R*step m)
    (h : Omits f b R) (y : 1 ≤ 10000 * scale m ^ 2 * ‖f b‖)
    (u : ‖f b‖ ≤ 10000 * scale m ^ 2) :
    100000 * ‖f x - f b‖ ≤ ‖f b‖ := by
  have s : x ∈ ball b (safe R) := by
    rw [mem_ball,safe,div_eq_mul_one_div]
    exact w.trans_lt (mul_lt_mul_of_pos_left (step_small _) p)
  obtain ⟨L,v,_,e⟩ := h.ana.exists_log h.nz
  have z := log_step v p (fun t r ↦ by rw [← e t r]; exact h.ne _ r) s
  have t := log_scale (norm_pos_iff.mpr (h.nz _ (mem_ball_self p))) y u
  rw [e b (mem_ball_self p),Complex.norm_exp,Real.log_exp] at t
  have a : ‖L x - L b‖ ≤ 1/200000 := by
    apply le_of_mul_le_mul_left _ p
    apply z.trans
    have k := mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 4096))
      t (by positivity) (by have := step_pos m; positivity)
    refine k.trans ?_
    unfold step
    field_simp
    linarith
  have d := Complex.norm_exp_sub_one_le (show ‖L x-L b‖ ≤ 1 by linarith only [a])
  rw [e x (safe_sub p s),e b (mem_ball_self p),show Complex.exp (L x)-Complex.exp (L b) =
      (Complex.exp (L x-L b)-1)*Complex.exp (L b) by
        rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel],norm_mul]
  linarith only [mul_le_mul_of_nonneg_right
    (show 100000 * ‖Complex.exp (L x-L b)-1‖ ≤ 1 by linarith only [a,d])
    (norm_nonneg (Complex.exp (L b)))]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
