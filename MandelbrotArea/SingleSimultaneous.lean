module

public import MandelbrotArea.SingleDigits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneously reading any finite list with a common denominator
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {α : Type} [Fintype α] {l : ℕ} {D A : α → ℕ}

open Fintype

@[expose] public def order (i : α) :=
  2 * card α + 4 + 2 * (equivFin α i).val

public lemma order_lo (i : α) : 2*card α+4 ≤ order i := by
  unfold order
  omega

public lemma order_hi (i : α) : order i+1 ≤ 2*(2*card α+4) := by
  unfold order
  have := (equivFin α i).isLt
  omega

public lemma order_sep (i j : α) (p : j ≠ i) :
    order j + 2 ≤ order i ∨ order i < order j := by
  have a : (equivFin α j).val ≠ (equivFin α i).val := fun h ↦
    p ((equivFin α).injective (Fin.ext h))
  unfold order
  omega

public lemma scale_pos (e : ℕ) : 0 < scale e := by unfold scale;positivity

public theorem simultaneous (x : α → ℕ) (p : 0 < l) :
    ∃ (N : ℕ → ℕ) (T : ℕ → ℝ), (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
      ∀ i, Tuned N T (order i+1) ((x i:ℝ)/l) := by
  classical
  let W := fun i : α ↦ scale (order i)
  let g := ∏ i, W i
  let A := fun i ↦ x i * (∏ j ∈ Finset.univ.erase i, W j)
  have u : 0 < g := Finset.prod_pos fun i _ ↦ scale_pos _
  have b : 0 < g*l := Nat.mul_pos u p
  have t := argument_near b order_lo A
  refine ⟨base (g*l),argument (g*l) order A,fun n ↦ (t.pos n).trans_le (t.above n),
    tendsto_atTop_mono t.above t.large,?_⟩
  intro i
  have e : (scale (order i):ℝ)*A i/(↑(g*l:ℕ):ℝ) = x i/(l:ℝ) := by
    have k : scale (order i) * A i = x i * g := by
      unfold A g
      rw [mul_left_comm]
      exact congrArg (x i * ·) (Finset.mul_prod_erase _ W (Finset.mem_univ i))
    rw [← Nat.cast_mul,k]
    push_cast
    field_simp
  rw [← e]
  exact argument_tuned b order_lo order_hi order_sep A i

end Single

end
end MandelbrotArea.Sharp
