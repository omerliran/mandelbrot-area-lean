module

public import MandelbrotArea.PushResponse
public import MandelbrotArea.CriticalJump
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
# The diagonal bound cannot certify small error at an infinite return

A nearest earlier visit supplies a term in the absolute condition
number when the final derivative is small.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

open Renorm Renorm.Visits

public lemma term_le (c : ℂ) (m : i ≤ n) : ‖dyn c i‖⁻¹ ≤ total n (invDyn c) := by
  rw [← norm_inv]
  exact Finset.single_le_sum (s:=Finset.range (n+1)) (f:=fun k ↦ ‖invDyn c k‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le m))

public theorem condition_lower (s : InfiniteReturns c) (n : ℕ) :
    1 ≤ 32 * ‖critical n c‖ * condition c n := by
  let e := ‖dyn c (n+1)‖
  have h : e = 2*‖critical n c‖*‖dyn c n‖ := by
    unfold e
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  suffices 1 ≤ 16*e*total n (invDyn c) by rw [h] at this; unfold condition; linarith only [this]
  have y : 0 ≤ e := norm_nonneg _
  by_cases a : e < 1/8
  · obtain ⟨k,t,v,_⟩ := jump_bounds s a
    have q := term_le c (show k+1 ≤ n from t)
    have u := norm_pos_iff.mpr (s.nonzero (k+1))
    have b := mul_le_mul v q (by positivity) (show 0 ≤ 16*e by positivity)
    rwa [mul_inv_cancel₀ u.ne'] at b
  have b := term_le c (Nat.zero_le n)
  rw [show dyn c 0 = 1 from rfl,norm_one,inv_one] at b
  nlinarith

public theorem scale_lower (s : InfiniteReturns c) (l : ‖critical n c‖ ≤ r)
    (w : condition c n ≤ B) : 1 ≤ 32*B*r := by
  have x : 0 ≤ condition c n := by unfold condition total; positivity
  have h := mul_le_mul w l (norm_nonneg _) (x.trans w)
  linarith only [condition_lower s n,h]

end
end MandelbrotArea.Periods.Pushforward
