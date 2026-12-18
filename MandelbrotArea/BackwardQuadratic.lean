module

public import MandelbrotArea.BackwardDoubling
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
# Using the first quadratic step in the disk contraction test
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public lemma quadratic_radius (d : c ∉ test (n+1)) (h : Pullback c w n R g)
    (p : 0 < b) (l : b ≤ 1) :
    b*‖deriv g 0‖ ≤ (1+b)^2 * (dist (g 0) c + (‖w‖+b*R)^2) := by
  by_contra! t
  let L := b/(1+b)^2 * ‖deriv g 0‖
  have e : dist (g 0) c + (‖w‖+b*R)^2 < L := by
    rw [show L = b*‖deriv g 0‖/(1+b)^2 by unfold L; ring,lt_div_iff₀ (by positivity),mul_comm]
    exact t
  have u := h.pos
  have v : 0 < ‖w‖+b*R := by positivity
  have y : ‖w‖+b*R < √(L-dist (g 0) c) := by
    rw [Real.lt_sqrt v.le]
    linarith only [e]
  refine d (disk_attracts (z := 0) v y ?_)
  intro z hz
  have z2 : ‖z‖^2 < L-dist (g 0) c :=
    (Real.lt_sqrt (norm_nonneg _)).mp (mem_ball_zero_iff.mp hz)
  have m : quad c z ∈ ball (g 0) L := by
    rw [mem_ball]
    have a := dist_triangle (quad c z) c (g 0)
    rw [quad,dist_eq_norm _ c,add_sub_cancel_right,norm_pow,dist_comm c] at a
    unfold quad
    linarith only [a,z2]
  obtain ⟨x,hx,t⟩ : quad c z ∈ g '' ball 0 b := by
    rcases l.eq_or_lt with rfl|l
    · apply koebe_quarter h.ana h.inj
      convert m using 2
      unfold L
      ring
    exact sharp_image h.ana h.inj p.le l m
  have k := (mem_ball_zero_iff.mp hx).trans_le l
  rw [iterate_succ_apply,← t,h.solves _ (mem_ball_zero_iff.mpr k),
    mem_closedBall,dist_zero_right]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.le,mul_comm b]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le u.le) _

public lemma quadratic (d : c ∉ test (n+1)) (h : Pullback c w n R g)
    (e : g 0 = quad c z) (p : 0 < b) (l : b ≤ 1) :
    2*‖z‖*(b*R) ≤ (1+b)^2 * (‖z‖^2 + (‖w‖+b*R)^2) * ‖mulAt c z (n+1)‖ := by
  have t := quadratic_radius d h p l
  rw [e,quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at t
  have y := h.slope Charts.center_mem
  rw [e] at y
  rw [NeutralCycle.weight_add c z n 1,mulAt_step c z 0]
  have m : point c z 1 = quad c z := rfl
  simp only [m,show mulAt c z 0 = 1 from rfl,show point c z 0 = z from rfl,mul_one,
    norm_mul,Complex.norm_two]
  have a := mul_le_mul_of_nonneg_right t (show 0 ≤ ‖mulAt c (quad c z) n‖*(2*‖z‖) by positivity)
  convert a using 1
  · rw [← y]; ring

end
end MandelbrotArea.Periods.Backward
