module

public import MandelbrotArea.LiftRetractionBasic

/-!
# Radial retraction onto the closed unit disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {z : ℂ} {r : ℝ}

public theorem clipAt_zero (p : 1 < r) (i : z ∈ ball (0:ℂ) r) : clipAt r 0 z = z := by
  change radialCut (r + 0 * (1-r)) z = z
  rw [zero_mul, add_zero]
  exact radialCut_fix (zero_lt_one.trans p) (mem_ball_zero_iff.mp i).le

public theorem clipAt_one (r : ℝ) (z : ℂ) : clipAt r 1 z ∈ closedBall (0:ℂ) 1 := by
  change radialCut (r + 1 * (1-r)) z ∈ closedBall (0:ℂ) 1
  rw [one_mul, add_comm r, sub_add_cancel, mem_closedBall_zero_iff, radialCut_norm zero_lt_one]
  exact min_le_left _ _

public theorem clipAt_fix (p : 1 < r) (s : I) (i : z ∈ closedBall (0:ℂ) 1) :
    clipAt r s z = z :=
  radialCut_fix (zero_lt_one.trans_le (clip_radius p s))
    ((mem_closedBall_zero_iff.mp i).trans (clip_radius p s))

public theorem clipAt_in (p : 1 < r) (s : I) (i : z ∈ ball (0:ℂ) r) :
    clipAt r s z ∈ ball (0:ℂ) r := by
  rw [mem_ball_zero_iff, clipAt, radialCut_norm (zero_lt_one.trans_le (clip_radius p s))]
  exact (min_le_right _ _).trans_lt (mem_ball_zero_iff.mp i)

public theorem clipAt_out (p : 1 < r) (s : I) (i : z ∉ disk) : clipAt r s z ∉ disk := by
  rw [disk, mem_ball_zero_iff, not_lt] at i ⊢
  rw [clipAt, radialCut_norm (zero_lt_one.trans_le (clip_radius p s))]
  exact le_min (clip_radius p s) i

end MandelbrotArea.Periods.Renorm.Coverage.Surface
