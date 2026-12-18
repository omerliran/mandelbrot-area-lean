module

public import MandelbrotArea.PushUpper
public import MandelbrotArea.InverseSums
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
# Reciprocal derivatives for a preimage which lands at zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

open Rigidity Rigidity.Backward

@[expose] public def sums (c z : ℂ) (n : ℕ) := total n (fun i ↦ (derivative c z i)⁻¹)

public lemma landing (h : Lands c z n) :
    Orbit c n (stateAt c z) (fun i ↦ (derivative c z i)⁻¹) := by
  refine ⟨inv_one,fun i _ ↦ iterate_succ_apply' _ _ _,?_⟩
  intro i b
  have v := mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (h.ne _ b)
  rw [Backward.next,mul_inv,← mul_assoc,mul_inv_cancel₀ v,one_mul]

public lemma preimage_bound (u : ‖c‖ ≤ 2) (e : (quad c)^[n] z = 0) : ‖z‖ ≤ 2 := by
  induction n generalizing z with
  | zero => rw [show z = 0 from e,norm_zero]; norm_num
  | succ n ih =>
    rw [iterate_succ_apply] at e
    have b := ih e
    have t := norm_sub_le (quad c z) c
    rw [quad,add_sub_cancel_right,norm_pow] at t
    unfold quad at b
    nlinarith

public theorem precritical (h : Lands c z n) (u : ‖c‖ ≤ 2) :
    1 ≤ 48 * sums c z n * ‖derivative c z n‖^2 *
      (2*‖partialSum c z n‖ + penalty ‖c-z‖) := by
  have q : stateAt c z n = 0 := h.end_x
  have d : stateAt c z 0 = z := rfl
  have a := (landing h).bound u (preimage_bound u h.end_x) (by rw [q,norm_zero]; norm_num)
  rw [q,norm_zero,show penalty 0 = 0 by simp [penalty],mul_zero,add_zero,d,norm_inv,inv_pow,
    ← one_div,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (h.nonzero le_rfl)))] at a
  unfold sums partialSum
  unfold signed at a
  linarith only [a]

public theorem vanishing (h : Lands c z n) (u : ‖c‖ ≤ 2) (e : partialSum c z n = 0) :
    1 ≤ 48 * sums c z n * phaseValue c n z * (2+Real.log (4/‖c-z‖)) := by
  have b := precritical h u
  rw [e,norm_zero,mul_zero,zero_add,penalty,derivative,gain_state] at b
  unfold phaseValue
  linarith only [b]

end
end MandelbrotArea.Periods.Pushforward
