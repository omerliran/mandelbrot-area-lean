module

public import MandelbrotArea.OriginLands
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
# Linear translations computed from the inverse derivatives

Each displacement is exactly the first-order motion of the point
that lands at zero. Its residual is the square of that displacement.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}

@[expose] public def adjust (c : ℂ) (n : ℕ) (G : ℕ → ℂ → ℂ) (w : ℂ) :=
  c + (G 0 w-c) / partialSum c (G 0 0) n

@[expose] public def motion (c : ℂ) (n : ℕ) (G : ℕ → ℂ → ℂ) (w : ℂ) (i : ℕ) :=
  velocity c (G 0 0) n i * (adjust c n G w - c)

@[expose] public def relative (c z : ℂ) (n i : ℕ) := ‖rest c z n i / partialSum c z n‖

@[expose] public def part (c z : ℂ) (n : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  ‖c-z‖ * ‖derivative c z i‖ / (2*‖stateAt c z i‖) *
    (t * (relative c z n i)^2 + 2*relative c z n i)

@[expose] public def sumCost (c z : ℂ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, part c z n t i


namespace StringOfDisks

variable {t : ℝ}
variable (h : StringOfDisks c n G)
include h

variable (b : partialSum c (G 0 0) n ≠ 0)

public lemma ana_adjust : AnalyticOnNhd ℂ (adjust c n G) disk :=
  fun w hw ↦ analyticAt_const.add
    (((h.hol _ (Nat.zero_le _) w hw).sub analyticAt_const).div_const)

include b in
public lemma inj_adjust : InjOn (adjust c n G) disk := by
  intro x hx y hy e
  exact h.inj _ (Nat.zero_le _) hx hy (sub_left_injective
    ((div_left_inj' b).mp (add_left_cancel e)))

omit h in
include b in
public lemma start (w : ℂ) : G 0 w+motion c n G w 0 = adjust c n G w := by
  have d := at_zero c (G 0 0) n
  rw [motion,adjust,← d]
  rw [← d] at b
  field_simp
  ring

omit h in
public lemma finish (w : ℂ) : motion c n G w n = 0 := by simp [motion,velocity,rest]

public lemma square (l : i < n) :
    residual (adjust c n G w) G (motion c n G w) i = (motion c n G w i)^2 := by
  rw [residual,h.step i l _ Charts.center_mem,motion,motion,h.landed.jet l,← h.state_eq l.le]
  unfold quad
  ring

public lemma amount (u : ‖w‖ < r) (l : r ≤ 1/8)
    (d : 2*r * scale G 0 ≤ ‖c-G 0 0‖) (i) :
    ‖motion c n G w i‖ ≤ 2*‖c-G 0 0‖*‖derivative c (G 0 0) i‖*relative c (G 0 0) n i := by
  have m : ‖G 0 w-c‖ ≤ 2*‖c-G 0 0‖ := by
    have t := size (h.hol _ (Nat.zero_le _)) (h.inj _ (Nat.zero_le _)) l
      (show ‖w‖ ≤ 5*r/4 by linarith [norm_nonneg w])
    rw [norm_sub_rev c] at d ⊢
    unfold scale at d
    linarith [norm_sub_le_norm_sub_add_norm_sub (G 0 w) (G 0 0) c]
  rw [motion,velocity,adjust,add_sub_cancel_left,norm_mul,norm_neg,norm_mul,norm_div,relative,norm_div]
  calc
    _ = ‖G 0 w-c‖ * ‖derivative c (G 0 0) i‖ *
        (‖rest c (G 0 0) n i‖ / ‖partialSum c (G 0 0) n‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (norm_nonneg _))
      (by positivity)

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
