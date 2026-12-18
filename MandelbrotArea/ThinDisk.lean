module

public import MandelbrotArea.EntirePath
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
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A holomorphic disk through both endpoints of a thin neighborhood of a segment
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

open Complex (log exp)

public lemma near_interval (z : ℂ) (t : 0 < δ) (l : -δ ≤ z.re) (r : z.re ≤ 1+δ)
    (b : |z.im| ≤ π*δ) :
    ∃ s ∈ Icc (0:ℝ) 1, dist z (s:ℂ) ≤ (1+π)*δ := by
  let u := max 0 (min 1 z.re)
  have d : |z.re-u| ≤ δ := by
    unfold u
    rcases le_total z.re 1 with a|a
    · rw [min_eq_right a]
      rcases le_total z.re 0 with e|e
      · rw [max_eq_left e,abs_le]; constructor <;> linarith
      rw [max_eq_right e,sub_self,abs_zero]; exact t.le
    rw [min_eq_left a,max_eq_right zero_le_one,abs_le]
    constructor <;> linarith
  refine ⟨u,⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  linarith only [d,b]

@[expose] public def strip (R : ℝ) (z : ℂ) := -log (1-z)/(R:ℂ)

public lemma strip_mem (h : z ∈ ball (0:ℂ) 1) : 1-z ∈ Complex.slitPlane := by
  left
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp h))

public lemma strip_analytic (R : ℝ) : AnalyticOnNhd ℂ (strip R) (ball 0 1) :=
  fun z hz ↦ ((show AnalyticAt ℂ (fun x ↦ 1-x) z from
    analyticAt_const.sub analyticAt_id).clog (strip_mem hz)).neg.div_const

public lemma strip_end (p : 0 < R) :
    strip R (1-(Real.exp (-R):ℂ)) = 1 := by
  rw [strip,sub_sub_cancel,← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,
    Complex.ofReal_neg,neg_neg,div_self (Complex.ofReal_ne_zero.mpr p.ne')]

public lemma strip_range (p : 0 < R) (h : z ∈ ball (0:ℂ) (1-Real.exp (-(R+1)))) :
    ∃ s ∈ Icc (0:ℝ) 1, dist (strip R z) (s:ℂ) ≤ (1+π)*R⁻¹ := by
  have v := mem_ball_zero_iff.mp h
  have a : Real.exp (-(R+1)) ≤ ‖1-z‖ := by
    have t := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at t
    linarith only [v,t]
  have b : ‖1-z‖ ≤ 2 := by
    have t := norm_sub_le (1:ℂ) z
    rw [norm_one] at t
    linarith only [v,t,Real.exp_pos (-(R+1))]
  have d := Real.log_le_log (Real.exp_pos _) a
  rw [Real.log_exp] at d
  have y := Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le a)
  apply near_interval _ (by positivity)
  · rw [strip,Complex.div_ofReal_re,Complex.neg_re,Complex.log_re,le_div_iff₀ p,
      neg_mul,inv_mul_cancel₀ p.ne']
    linarith only [b,y]
  · rw [strip,Complex.div_ofReal_re,Complex.neg_re,Complex.log_re,div_le_iff₀ p,
      add_mul,inv_mul_cancel₀ p.ne']
    linarith only [d]
  · rw [strip,Complex.div_ofReal_im,Complex.neg_im,Complex.log_im,abs_div,abs_neg,
      abs_of_pos p,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (by positivity)

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
