module

public import MandelbrotArea.CircleState
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The impulse response

The scalar input is C at time zero and vanishes from then on. The total
energy of the states is a decreasing function of the positive time index.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


public structure Impulse (D : Distribution) (C : ℝ) (f : ℕ → ℂ) : Prop where
  gap : D.mass < C
  start : f 0 = 1
  free : ∀ n, D.drive C f (n+1) = 0

public lemma Distribution.drive_zero (D : Distribution) (C : ℝ) (f : ℕ → ℂ) :
    D.drive C f 0 = C * f 0 := by
  simp [drive,mix,state]

namespace Impulse

variable (h : Impulse D C f)
include h

public lemma pos : 0 < C := D.mass_nonneg.trans_lt h.gap

public lemma input : D.drive C f 0 = C := by rw [D.drive_zero,h.start,mul_one]

public theorem account (n : ℕ) :
    D.energy f (n+1) + (C-D.mass) * (∑ j ∈ Finset.range (n+1), ‖f j‖^2) = C := by
  induction n with
  | zero =>
    simpa [h.input,h.start,D.energy_zero] using D.balance C f 0
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,add_comm ((C-D.mass) * ∑ _ ∈ _, _),← add_assoc,
      D.balance C,h.free,zero_mul,Complex.zero_re,add_zero]
    exact ih

public lemma bounded (n : ℕ) : D.energy f n ≤ C := by
  cases n with
  | zero => rw [D.energy_zero]; exact h.pos.le
  | succ n =>
    rw [← h.account n] -- only on the right
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.gap.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

public theorem square_sum : Summable (fun j ↦ ‖f j‖^2) := by
  apply summable_of_sum_range_le (c := C/(C-D.mass)) fun _ ↦ sq_nonneg _
  intro n
  rw [le_div_iff₀ (sub_pos.mpr h.gap),mul_comm]
  cases n with
  | zero => simpa using h.pos.le
  | succ n =>
    calc
      _ ≤ _ := le_add_of_nonneg_left (D.energy_nonneg f (n+1))
      _ = _ := h.account n

public theorem decay : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _)] using h.square_sum.tendsto_atTop_zero.sqrt

public lemma mix_zero : Tendsto (D.mix f) atTop (𝓝 0) := by
  have t := h.decay.const_mul (-(C:ℂ)/2)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have p := h.free n
  unfold Distribution.drive at p
  linear_combination -p / 2

end Impulse

end
end MandelbrotArea.Periods.Resolvent
