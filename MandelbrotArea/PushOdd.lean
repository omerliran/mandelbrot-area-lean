module

public import MandelbrotArea.PushContraction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The integral loss caused by an odd simple pole at zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

@[expose] public def drop (H : ℂ → ℂ) (a : ℂ) (z : ℂ) :=
  ‖a/z‖ - 2 * ‖H z‖

@[expose] public def budget (H : ℂ → ℂ) (a : ℂ) (r : ℝ) (z : ℂ) :=
  ‖H z+a/z‖ - (ball (0:ℂ) r).indicator (drop H a) z

public lemma room (H : ℂ → ℂ) (a : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ budget H a r z := by
  unfold budget
  by_cases h : z ∈ ball (0:ℂ) r
  · rw [indicator_of_mem h,drop]
    have k := norm_sub_norm_le (a/z) (-H z)
    rw [norm_neg,sub_neg_eq_add,add_comm (a/z)] at k
    linarith only [k,norm_nonneg (H z)]
  simp [h]

public lemma pair (H : ℂ → ℂ) (a : ℂ) (r : ℝ) (z : ℂ) :
    ‖H z+H (-z)‖ ≤ budget H a r z + budget H a r (-z) := by
  have k : H z+H (-z) = H z+a/z + (H (-z) + a/(-z)) := by rw [div_neg]; ring
  unfold budget
  rw [k]
  by_cases h : ‖z‖ < r
  · simpa only [indicator_of_mem (mem_ball_zero_iff.mpr h),
      indicator_of_mem (show -z ∈ ball (0:ℂ) r by simpa using h),drop,div_neg,← sub_eq_add_neg,norm_neg]
      using pair_cost (H z) (H (-z)) (a/z)
  simpa [mem_ball_zero_iff,h] using norm_add_le (H z + a/z) (H (-z) + a/(-z))

public lemma atom (a b z : ℂ) (R : ℝ) :
    IntegrableOn (fun w ↦ b/(w-a)) (ball z R) := by
  simp only [div_eq_mul_inv]
  exact (inv_integrable a z R).const_mul b

public lemma center (a : ℂ) (R : ℝ) : IntegrableOn (fun w ↦ a/w) (ball 0 R) := by
  simpa using atom 0 a 0 R

public lemma budget_integrable (v : IntegrableOn H (ball 0 4)) (a : ℂ) (r : ℝ) :
    IntegrableOn (budget H a r) (ball 0 4) := by
  have l := center a 4
  have k : IntegrableOn (drop H a) (ball 0 4) := l.norm.sub (v.norm.const_mul 2)
  exact (v.add l).norm.sub (k.indicator measurableSet_ball)

public theorem drop_mass (v : IntegrableOn H (ball 0 4)) (a : ℂ) (p : 0 < r) (l : r ≤ 4) :
    (∫ z in ball (0:ℂ) 4, budget H a r z) =
      (∫ z in ball (0:ℂ) 4, ‖H z+a/z‖) - (2*π*r*‖a‖ - 2*(∫ z in ball 0 r, ‖H z‖)) := by
  have m := center a 4
  have k : IntegrableOn (drop H a) (ball 0 4) := m.norm.sub (v.norm.const_mul 2)
  have b : ball (0:ℂ) r ⊆ ball 0 4 := ball_subset_ball l
  have x : IntegrableOn (fun z ↦ ‖H z+a/z‖) (ball 0 4) := (v.add m).norm
  have y : IntegrableOn ((ball (0:ℂ) r).indicator (drop H a)) (ball 0 4) := k.indicator measurableSet_ball
  unfold budget
  rw [integral_sub x y,
    setIntegral_indicator measurableSet_ball,inter_eq_right.mpr b]
  unfold drop
  rw [integral_sub (center a r).norm ((v.mono_set b).norm.const_mul 2),integral_const_mul]
  simp_rw [norm_div,div_eq_mul_inv]
  rw [integral_const_mul,pole_mass₀ p.le]
  ring

end
end MandelbrotArea.Periods.Pushforward
