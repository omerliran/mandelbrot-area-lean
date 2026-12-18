module

public import MandelbrotArea.StringTransit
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transporting the scale of a close pair along a common orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence

/-- The second center has an inverse chart containing the first. -/
@[expose] public def contact (G : ℕ → ℂ → ℂ) (i j : ℕ) :=
  dist (G i 0) (G j 0) ≤ scale G j/128

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

public lemma inner_upper (m : ‖w‖ ≤ 1/32) (b : j ≤ n) :
    ‖deriv (G j) w‖ ≤ 4/3*scale G j := by
  have l : ‖w‖ < 1 := by linarith
  have k := Univalent.derivative_upper (h.hol _ b) (h.inj _ b) l
  rw [le_div_iff₀ (by have := sub_pos.mpr l; positivity)] at k
  have p : (31/32:ℝ)^3 ≤ (1-‖w‖)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  unfold scale
  linarith only [k,mul_le_mul_of_nonneg_left m (norm_nonneg (deriv (G j) 0)),
    mul_le_mul_of_nonneg_left p (norm_nonneg (deriv (G j) w)),norm_nonneg (deriv (G j) 0)]

public lemma locate (d : contact G i j) (b : j ≤ n) :
    ∃ v, ‖v‖ ≤ 1/32 ∧ G j v = G i 0 := by
  unfold contact scale at d
  rw [dist_eq_norm] at d
  obtain ⟨v,m,t⟩ := slide (w:=0) (z:=G i 0-G j 0) (h.hol j b) (h.inj j b)
    (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) (by linarith)
  rw [sub_zero] at m
  rw [add_sub_cancel] at t
  exact ⟨v,m,t⟩

public theorem shift (d : contact G i j) (l : i ≤ j) (b : j ≤ n) :
    ‖G (i+(n-j)) 0‖ ≤ scale G n/16 ∧
    scale G i * scale G n ≤ 2 * scale G j * scale G (i+(n-j)) := by
  obtain ⟨v,m,t⟩ := h.locate d b
  have a : v ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  have e : j+(n-j) ≤ n := by omega
  have k : i+(n-j) ≤ n := by omega
  constructor
  · have u := size (h.hol n le_rfl) (h.inj _ le_rfl) (show (1:ℝ)/32 ≤ 1/8 by norm_num)
      (show ‖v‖ ≤ 5*(1/32)/4 by linarith)
    rw [h.final,sub_zero] at u
    rw [h.iterate Charts.center_mem k,← t,← h.iterate a e,Nat.add_sub_of_le b,scale]
    linarith
  have u := h.deriv_step e a
  rw [Nat.add_sub_of_le b,t] at u
  have y := h.deriv_step k Charts.center_mem
  have o := (edge (h.hol n le_rfl) (h.inj n le_rfl) (show (1:ℝ)/8 ≤ 1/8 by norm_num)
    (show ‖v‖ ≤ (1/8)/4 by linarith)).1
  have f := h.inner_upper m b
  unfold scale at *
  have g : 3 * ‖deriv (G n) 0‖ ≤
      6 * ‖mulAt c (G i 0) (n-j)‖ * ‖deriv (G j) 0‖ := by
    linarith only [o,u,mul_le_mul_of_nonneg_left f (norm_nonneg (mulAt c (G i 0) (n-j))),
      norm_nonneg (deriv (G n) 0)]
  rw [← y]
  linarith only [mul_le_mul_of_nonneg_left g (norm_nonneg (deriv (G i) 0))]

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
