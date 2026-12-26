module

public import MandelbrotArea.WideBandBasic
import Mathlib.Tactic.Linarith

/-!
# Rank bound for every interval outside a buffered passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {z : ℂ}

private theorem separated_rank {p q r x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hx : -r ≤ x) (gap : 4*r < p ∨ 4*q < r) :
    2*r*(q-p) < r^2 + (p+q)*x + p*q := by
  have low := mul_le_mul_of_nonneg_left hx (add_pos hp hq).le
  rcases gap with g | g
  · have h : 0 < p - 3*r := by linarith only [hr, g]
    nlinarith only [low, sq_nonneg r, mul_pos hp hr, mul_pos hq h]
  · have h : 0 < r - 3*q := by linarith only [hq, g]
    nlinarith only [low, mul_pos hr h, mul_pos hp hr, mul_pos hp hq]

private theorem radius_order {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : abscissa p ≤ abscissa q) : p ≤ q := by
  have b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h Real.pi_pos.le)
  rwa [exp_abscissa hp, exp_abscissa hq] at b

/-- Every other interval from the starting side lies wholly beyond
one of the radial buffers, so its rank is strictly below the threshold. -/
public theorem Passage.below (m : z ∈ E.padded) (a : E.start = F.start) (e : E ≠ F) :
    (unfoldLevel z).im * F.finish.rank (E.start.lift z) < -2 * ‖unfoldLevel z‖ := by
  have gap : 4*‖unfoldLevel z‖ < F.near ∨ 4*F.far < ‖unfoldLevel z‖ := by
    rw [unfold_norm]
    rcases Passage.order a e with h | h
    · exact .inl (m.2.2.trans_le (radius_order E.data.far_pos F.data.near_pos h))
    · exact .inr ((mul_le_mul_of_nonneg_left
        (radius_order F.data.far_pos E.data.near_pos h) (by linarith)).trans_lt m.2.1)
  have pos : 0 < ‖unfoldLevel z‖ := by rw [unfold_norm]; exact Real.exp_pos _
  have h := separated_rank F.data.near_pos F.data.far_pos pos
    (abs_le.mp (Complex.abs_re_le_norm (unfoldLevel z))).1 gap
  rw [a, Side.rank, ← mul_lt_mul_iff_right₀ (sub_pos.mpr F.data.far), ← mul_assoc,
    F.data.rank (F.start.into m.1) (F.start.lifted m.1)]
  linarith only [h]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
