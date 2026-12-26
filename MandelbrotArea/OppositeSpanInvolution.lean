module

public import MandelbrotArea.OppositeSpanBasic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
# A deck transformation whose square is the identity
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P g : ℂ → ℂ} {a : ℂ}

/-- On the segment from zero to the pole parameter, the fixed point
equation for the disk involution reduces to a real equation. -/
private theorem mobius_fixed (i : a ∈ disk) : ∃ x ∈ disk, mobius a x = x := by
  have h := mem_ball_zero_iff.mp i
  let F (t : ℝ) := 1 - t - t * (1 - ‖a‖ ^ 2 * t)
  have signs : (0:ℝ) ∈ Ioo (F 1) (F 0) := by
    have sq : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h (by decide)
    simp [F, sq]
  obtain ⟨t, j, root⟩ := intermediate_value_Ioo' zero_le_one
    (show ContinuousOn F (Icc 0 1) by unfold F; fun_prop) signs
  have small : ‖a * (t:ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos j.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) j.2.le).trans_lt h
  have eq := congrArg Complex.ofReal (sub_eq_zero.mp root)
  push_cast at eq
  refine ⟨_, mem_ball_zero_iff.mpr small, ?_⟩
  rw [mobius_def, div_eq_iff (mobius_denom_ne_zero h small),
    ← mul_assoc (conj a), Complex.conj_mul', mul_assoc a, ← eq, mul_sub, mul_one]

/-- An involution has an interior fixed point, so deck freeness forces
it to agree with the identity throughout the closed disk. -/
public theorem ClosedDeck.no_involution (p₀ : Projection U P) (o : IsOpen U)
    (w₀ : ClosedDeck P g) (v₀ : EqOn (g ∘ g) id disk) :
    EqOn g id (closedBall (0:ℂ) 1) := by
  have done {x : ℂ} (j : x ∈ disk) (e : g x = x) : EqOn g id (closedBall 0 1) :=
    w₀.agree (ClosedDeck.identity P) (w₀.same (ClosedDeck.identity P).toDeck p₀ o j e)
  obtain ⟨a, i, v, _, form⟩ := w₀.form
  have zero : g a = 0 := by rw [form _ (ball_subset_closedBall i), mobius_self, mul_zero]
  by_cases n : a = 0
  · exact done i (zero.trans n.symm)
  have swap : g (g a) = a := v₀ i
  rw [zero, form _ (mem_closedBall_self zero_le_one), mobius_zero] at swap
  have rot : v = 1 := mul_right_cancel₀ n (swap.trans (one_mul a).symm)
  obtain ⟨x, j, fixed⟩ := mobius_fixed i
  apply done j
  rw [form _ (ball_subset_closedBall j), rot, one_mul, fixed]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
