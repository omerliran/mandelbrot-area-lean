module

public import MandelbrotArea.StripBarrierHigh
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pointwise comparison of source and target heights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {p q s t u v a b c r : ℝ} {x y z : ℂ} {n : ℤ}
/-- The matched lift cannot rise by as much as the height of
the lowest guaranteed line. -/
public theorem StripWindow.upper (d : StripWindow f p q a b) (m : z ∈ band 1) :
    (f z).im < a+z.im := by
  have shift : StripShift (fun w => f w - w) 1 p (q-p) := by
    refine ⟨d.pos,fun w h => (d.reg w h).sub analyticAt_id,fun w h => ?_⟩
    rw [d.step w h,Complex.ofReal_sub]
    ring
  obtain ⟨s,v,k⟩ := d.low
  rw [← sub_lt_iff_lt_add,← Complex.sub_im]
  apply shift.barrier v (show 1-a < 1 by linarith [d.start]) _ _ z m
  · intro w h i
    rw [Complex.sub_im]
    exact (sub_lt_self _ h.1).trans (k (show w ∈ band s from ⟨h.1,i⟩)).2
  intro w h i
  rw [Complex.sub_im]
  linarith only [i,(d.into h).2]

/-- The image height dominates the source height times the
highest guaranteed line. -/
public theorem StripWindow.lower (d : StripWindow f p q a b) (m : z ∈ band 1) :
    b*z.im ≤ (f z).im := by
  have shift : StripShift (fun w => (b:ℂ)*w - f w) 1 p (b*p-q) := by
    refine ⟨d.pos,fun w h => (analyticAt_const.mul analyticAt_id).sub (d.reg w h),fun w h => ?_⟩
    rw [d.step w h,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  obtain ⟨t,v,k⟩ := d.high
  have u := d.start.trans d.span
  by_contra! e
  let r := b*z.im - (f z).im
  have l : 0 < r := sub_pos.mpr e
  have S (w : ℂ) : ((b:ℂ)*w - f w).im = b*w.im-(f w).im := by simp
  have j : ((b:ℂ)*z - f z).im < r := by
    apply shift.barrier l v _ _ z m
    · intro w h i
      rw [S]
      exact (sub_lt_self _ (d.into h).1).trans
        ((mul_lt_of_lt_one_left h.1 d.stop).trans i)
    intro w h i
    rw [S]
    exact (sub_neg.mpr ((mul_lt_of_lt_one_right u h.2).trans (k w h i))).trans l
  rw [S] at j
  exact lt_irrefl r j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
