module

public import MandelbrotArea.SingleFormulaContinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A polynomial at integer inputs and one real coordinate
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

variable {β : Type} [Fintype β]

@[expose] public def point (s : ℝ) (z : β → ℤ) : Option β → ℝ
  | none => s
  | some i => z i

@[expose] public def read (t : ℝ) (i : Option β) : ℝ :=
  match i with
  | none => signal (order (none : Option β)+1) t
  | some a => value (order (some a)+1) t

@[expose] public def width (t : ℝ) (i : Option β) : ℝ :=
  match i with
  | none => 0
  | some a => toll (order (some a)+1) t

@[expose] public def line (f : Formula (Option β)) (t : ℝ) :=
  f.lower (read t) (width t)

public theorem upper (f : Formula (Option β)) (p : 0 ≤ t) :
    ∃ (s : ℝ) (z : β → ℤ), line f t ≤ f.eval (point s z) := by
  refine ⟨signal (order (none : Option β)+1) t,fun i ↦ rounded (order (some i)+1) t,
    Formula.le ?_ _⟩
  rintro (_|i)
  · simp [read,width,point]
  exact close _ p

public theorem approaches (f : Formula (Option β)) (p : 0 < m) (z : β → ℕ) :
    ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
      Tendsto (fun n ↦ line f (T n)) atTop
        (𝓝 (f.eval (point (m:ℝ)⁻¹ fun i ↦ (z i:ℤ)))) := by
  let X : Option β → ℕ := fun i ↦ i.elim 1 (fun j ↦ z j * m)
  obtain ⟨N,T,a,b,u⟩ := simultaneous X p
  have h (i : β) : Tuned N T (order (some i)+1) (z i:ℝ) := by
    have q : (X (some i):ℝ)/m = z i := by
      change (↑(z i * m):ℝ)/m = z i
      rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
    rw [← q];exact u _
  refine ⟨T,a,b,Formula.limit (X:=fun n ↦ read (T n)) (R:=fun n ↦ width (T n)) ?_ ?_ f⟩
  · rintro (_|i)
    · simpa [read,point,X] using (u none).signal_limit
    simpa [read,point] using (h i).value_limit
  rintro (_|i)
  · exact tendsto_const_nhds
  exact (h i).toll_limit

end Single

end
end MandelbrotArea.Sharp
