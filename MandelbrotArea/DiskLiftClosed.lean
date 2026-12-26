module

public import MandelbrotArea.DiskLiftBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Möbius involutions on the closed unit disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {a z : ℂ}

private theorem denom_closed (v : a ∈ disk) (w : z ∈ closedBall (0:ℂ) 1) :
    1 - conj a * z ≠ 0 := by
  have q : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) (mem_closedBall_zero_iff.mp w)).trans_lt
      (mem_ball_zero_iff.mp v)
  apply sub_ne_zero.mpr
  intro e
  rw [← e, norm_one] at q
  exact lt_irrefl _ q

public theorem mob_edge (v : a ∈ disk) (q : ‖z‖ = 1) : ‖mobius a z‖ = 1 := by
  have m : 1 - conj a * z = conj (z - a) * z := by
    rw [map_sub, sub_mul, Complex.conj_mul', q]
    norm_num
  have ne : a ≠ z := fun e => (mem_ball_zero_iff.mp v).ne ((congrArg norm e).trans q)
  rw [mobius_def, norm_div, m, norm_mul, Complex.norm_conj, q, mul_one, norm_sub_rev z a,
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]

public theorem mob_closed (v : a ∈ disk) :
    AnalyticOnNhd ℂ (mobius a) (closedBall 0 1) ∧
    MapsTo (mobius a) (closedBall 0 1) (closedBall 0 1) ∧
    ∀ z ∈ closedBall 0 1, mobius a (mobius a z) = z := by
  have into : MapsTo (mobius a) (closedBall 0 1) (closedBall 0 1) := by
    intro z w
    apply mem_closedBall_zero_iff.mpr
    rcases (mem_closedBall_zero_iff.mp w).lt_or_eq with h | h
    · exact (norm_mobius_lt_one (mem_ball_zero_iff.mp v) h).le
    exact (mob_edge v h).le
  refine ⟨fun z w => ?_, into, fun z w => ?_⟩
  · exact (analyticAt_const.sub analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (denom_closed v w)
  have n := denom_closed v w
  have m := denom_closed v (into w)
  simp only [mobius_def] at m ⊢
  rw [div_eq_iff m, ← mul_left_inj' n]
  simp only [sub_mul, div_mul_cancel₀ _ n, mul_assoc]
  ring

/-- The same derivative formula holds at the boundary. -/
public theorem mob_deriv_closed (v : a ∈ disk) (w : z ∈ closedBall (0:ℂ) 1) :
    deriv (mobius a) z = (‖a‖ ^ 2 - 1 : ℂ) / (1 - conj a * z) ^ 2 := by
  have h := ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (denom_closed v w)
  simpa [sub_mul, Complex.mul_conj', mul_comm z] using! h.deriv

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
