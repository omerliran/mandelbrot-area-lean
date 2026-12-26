module

public import MandelbrotArea.PhysicalRoomBasic
import MandelbrotArea.SurgeryHalfPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Comparing the distance to the unit circle in a physical ball

At a point in the half-radius ball the supporting real part is
one minus the squared norm. Harnack compares it to the real part
at the center, which bounds the distance to the circle from above.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {x y : ℂ} {R : ℝ} {f : ℂ → ℂ}

/-- A holomorphic disk-valued map retains at least a sixth of its
central distance to the unit circle throughout the half-radius ball. -/
public theorem local_margin (q : 0 < R) (t : AnalyticOnNhd ℂ f (ball x R))
    (v : MapsTo f (ball x R) disk) (p : dist x y < R/2) :
    1 - ‖f x‖ ≤ 6 * (1 - ‖f y‖) := by
  have hy : y ∈ ball x R := mem_ball.mpr (by rw [dist_comm]; linarith)
  have b : ‖f y‖ < 1 := mem_ball_zero_iff.mp (v hy)
  let g (z : ℂ) := 1 - conj (f y) * f z
  have a : AnalyticOnNhd ℂ g (ball x R) := fun z hz ↦
    analyticAt_const.sub (analyticAt_const.mul (t z hz))
  have low (z : ℂ) : 1 - ‖f z‖ ≤ (g z).re := by
    unfold g
    rw [Complex.sub_re,Complex.one_re]
    apply sub_le_sub_left
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le
  have pos (z : ℂ) (hz : z ∈ ball x R) : 0 < (g z).re :=
    (sub_pos.mpr (mem_ball_zero_iff.mp (v hz))).trans_le (low z)
  have k := Surgery.Terminal.half_plane q (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) a pos (y:=y) (mem_closedBall.mpr (by rw [dist_comm]; linarith))
  have e : (g y).re = 1 - ‖f y‖^2 := by
    unfold g
    rw [Complex.sub_re,Complex.one_re,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  linarith only [k,e,low x,sq_nonneg (1-‖f y‖)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
