module

public import MandelbrotArea.RealOrder
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A two-level exclusion

A product of the form (1−x)x² is at most 4/27. Apply this to the
normalized third critical visit. The next return cannot then have
the required order if the original ratio exceeds 221/500.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

private lemma cubic_test {r s x : ℝ} (u : 0 ≤ x)
    (a : r < 545/1000) (b : s < 545/1000)
    (k : (1-r*s)*r^2 ≤ (1-x)*x^2) : r < 442/1000 := by
  by_contra! l
  have f : (1-x)*x^2 ≤ 4/27 := by
    linarith [mul_nonneg (sq_nonneg (x-2/3)) (show 0 ≤ x+1/3 by linarith)]
  have t : r^2*(1-r*(545/1000)) ≤ 4/27 := by
    linarith [mul_le_mul_of_nonneg_left b.le (show 0 ≤ r^3 from
      pow_nonneg (by linarith : 0 ≤ r) _)]
  have q : 0 ≤ r + 442/1000 - 545/1000*(r^2+r*(442/1000)+(442/1000)^2) := by
    nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr l) q]

namespace Bend

variable {j : ℕ} {t : ℝ} (d : Bend j t) (h : Turns t)
include d h

public theorem simpler : Simple (j+1) t := by
  refine ⟨d.sign h,?_,?_⟩
  · intro u k
    have a := d.order h k
    have b := (abs_nonneg _).trans_lt a.1
    rw [m]
    exact mul_pos (mul_pos (mul_pos (by norm_num) b) (d.slope _ (Simple.sub h k)))
      (d.slope _ (d.lands h k))
  · intro u k
    have a := d.order h k
    have b := (abs_nonneg _).trans_lt a.1
    rw [e]
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith)
      (d.convex _ (Simple.sub h k))) (d.slope _ (d.lands h k)).le)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (d.flat _ (d.lands h k))))

public theorem coarse : ratio j t < 442/1000 := by
  have a := d.third h
  have l := (d.head h).1.le
  apply cubic_test (l.trans a.1.le) (d.cutoff h) ((d.simpler h).cutoff h)
  have k := d.secant (d.ratio_input h) (x := ratio j t ^ 2)
    (⟨sq_nonneg _,pow_le_one₀ (l.trans a.1.le) a.2⟩ :
      F j t (ratio j t ^ 2)^2 ∈ Icc (0:ℝ) 1) (pow_le_pow_left₀ l a.1.le 2)
  rwa [d.twice h] at k

end Bend

end
end MandelbrotArea.Periods.Doubling
