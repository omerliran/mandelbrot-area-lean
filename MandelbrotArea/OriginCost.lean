module

public import MandelbrotArea.OriginShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cost of the moving coordinates

Only terms with one or two factors of a normalized signed tail
remain. There is no sum of the bare dynamical weights.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


namespace StringOfDisks

variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}

variable {t : ℝ}
variable (h : StringOfDisks c n G)
include h

variable (b : partialSum c (G 0 0) n ≠ 0)

public lemma step_cost (u : ‖w‖ < r) (l : r ≤ 1/8)
    (d : 2*r*scale G 0 ≤ ‖c-G 0 0‖) (e : ‖c-G 0 0‖ = t*r*scale G 0) (j : i < n) :
    charge r (adjust c n G w) G (motion c n G w) i ≤ 16*r*part c (G 0 0) n t i := by
  have k := h.amount u l d i
  have y := h.positive j
  have v := lt_of_le_of_lt (norm_nonneg _) u
  rw [charge,h.square j,norm_pow]
  refine (div_le_iff₀ y).mpr ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) k 2)
    (mul_le_mul_of_nonneg_left k (by unfold scale; positivity))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [part,h.scale_eq j.le,h.scale_eq j,next,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,e]
  have p := norm_pos_iff.mpr (h.landed.ne _ j)
  apply le_of_eq
  field_simp
  ring

include b in
public theorem passage (p : 0 < r) (l : r ≤ 1/8)
    (d : 2*r*scale G 0 ≤ ‖c-G 0 0‖) (e : ‖c-G 0 0‖ = t*r*scale G 0)
    (v : 64*sumCost c (G 0 0) n t ≤ 1) : Passage c n G r (adjust c n G) := by
  refine ⟨h,p,l,h.ana_adjust,h.inj_adjust b,?_⟩
  intro w hw
  refine ⟨motion c n G w,start b w,finish w,?_⟩
  refine le_trans (b := 16*r*sumCost c (G 0 0) n t) ?_ (by linarith [mul_le_mul_of_nonneg_left v p.le])
  rw [spent,sumCost,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ j ↦ h.step_cost hw l d e (Finset.mem_range.mp j)

include b in
public theorem ratio (d : 2*r*scale G 0 ≤ ‖c-G 0 0‖) :
    comparison c n G (adjust c n G) r ≤ 3/2*phaseValue c n (G 0 0) := by
  have a := (h.hol _ (Nat.zero_le _) _ Charts.center_mem).differentiableAt.hasDerivAt
  have y : deriv (adjust c n G) 0 = deriv (G 0) 0 / partialSum c (G 0 0) n :=
    (((a.sub_const _).div_const _).const_add _).deriv
  have q := norm_pos_iff.mpr b
  have v := h.positive (Nat.zero_le _)
  rw [comparison,excursion,y,show c-adjust c n G 0 =
    -((G 0 0-c)/partialSum c (G 0 0) n) by unfold adjust; abel,norm_neg,norm_div,norm_div,
    norm_sub_rev,show ‖deriv (G 0) 0‖ = scale G 0 by rfl,
    div_div_div_cancel_right₀ q.ne',h.scale_eq le_rfl,phaseValue,derivative,gain_state]
  field_simp
  nlinarith

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
