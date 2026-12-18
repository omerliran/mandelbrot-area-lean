module

public import MandelbrotArea.CircleDissipation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Superposition and a delayed copy of the unit impulse

The output energy of a sum is bounded by twice the sum of the energies.
Consequently the translated cross terms dissipate as well.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


@[expose] public def echo (f : ℕ → ℂ) (k n : ℕ) : ℂ :=
  if k ≤ n then f n + f (n-k) else f n

public lemma echo_add (f : ℕ → ℂ) (k n : ℕ) : echo f k (n+k) = f (n+k) + f n := by
  simp [echo]

public lemma state_before (f : ℕ → ℂ) (w : Phase) {n k : ℕ} (p : n ≤ k) :
    state (echo f k) w n = state f w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,state.eq_2 f w,ih (by omega),echo,ite_eq_right (by omega)]

public lemma state_echo (f : ℕ → ℂ) (w : Phase) (k n : ℕ) :
    state (echo f k) w (n+k) = state f w (n+k) + state f w n := by
  induction n with
  | zero => rw [zero_add,state_before f w le_rfl,state.eq_1,add_zero]
  | succ n ih =>
    rw [Nat.succ_add,state,ih,echo_add,state.eq_2 f w (n+k),state.eq_2 f w n]
    ring

public lemma drive_echo (D : Distribution) (C : ℝ) (f : ℕ → ℂ) (k n : ℕ) :
    D.drive C (echo f k) (n+k) = D.drive C f (n+k) + D.drive C f n := by
  have t : D.mix (echo f k) (n+k) = D.mix f (n+k) + D.mix f n := by
    unfold Distribution.mix
    rw [← (D.mix_sum f _).tsum_add (D.mix_sum f _)]
    exact tsum_congr fun w ↦ by rw [state_echo,mul_add]
  unfold Distribution.drive
  rw [t,echo_add]
  ring

public lemma energy_before (D : Distribution) (f : ℕ → ℂ) (k : ℕ) :
    D.energy (echo f k) k = D.energy f k :=
  tsum_congr fun w ↦ by rw [state_before f w le_rfl]

public lemma energy_echo (D : Distribution) (f : ℕ → ℂ) (k n : ℕ) :
    D.energy (echo f k) (n+k) ≤ 2 * (D.energy f (n+k) + D.energy f n) := by
  unfold Distribution.energy
  have y := (D.energy_sum f (n+k)).add (D.energy_sum f n)
  rw [← (D.energy_sum f _).tsum_add (D.energy_sum f _),← tsum_mul_left]
  refine (D.energy_sum _ _).tsum_le_tsum ?_ (y.mul_left _)
  intro w
  rw [state_echo,← mul_add,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (D.nonneg w)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith only [sq_nonneg (‖state f w (n+k)‖ - ‖state f w n‖)]

public theorem Impulse.echo_zero (h : Impulse D C f) (k : ℕ) :
    Tendsto (fun n ↦ D.energy (echo f k) (n+k)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ D.energy_nonneg _ _) (energy_echo D f k)
  have t := (((tendsto_add_atTop_iff_nat k).mpr h.dissipates).add h.dissipates).const_mul 2
  simpa using t

end
end MandelbrotArea.Periods.Resolvent
