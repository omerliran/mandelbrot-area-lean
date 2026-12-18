module

public import MandelbrotArea.SquareExpansion
public import MandelbrotArea.QuadraticRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The separated zeta value and its absolute convergence
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

open PolynomialGrid
variable {α : Type} {n : ℕ} {a : ℝ}
  (p : MvPolynomial α ℤ) (j : α ≃ Fin n) (i : α)

open Register (Dim rows count loc)

@[expose] public def simple :=
  series (rows p j) (loc p j i) (count p n)

@[expose] public def normal :=
  scale (copies (Dim p n) (count p n)) (Fintype.card (Rows (rows p j)))

public theorem simple_sum (h : HasSum (PolynomialGrid.weight p i) a) :
    HasSum (simple p j i) (a * normal p j) := by
  have s := Register.valid p j i h
  have t : Summable (charge (weight (loc p j i)) (rows p j).diff (count p n)) :=
    bounded_charge (Register.controlled p j) (b:=Register.base p j i) (fun _ ↦ Nat.succ_pos _)
      s.summable
  exact expanded (rows p j) (loc p j i) t s

variable {d : ℕ → ℕ}

@[expose] public def point (q : Data d) := simple q.p finSumFinEquiv (.inl 2)

@[expose] public def zeta (q : Data d) :=
  (∑' u, point q u) / normal q.p finSumFinEquiv

public theorem absolute (q : Data d) (h : Summable (ArithmeticTerm.jump d)) :
    Summable (point q) :=
  (simple_sum q.p finSumFinEquiv _ (weighted q.spec h.hasSum)).summable

public theorem value (q : Data d) (h : HasSum (ArithmeticTerm.jump d) a) : zeta q = a := by
  have z : 0 < normal q.p finSumFinEquiv := scale_pos _ _
  rw [zeta,point,(simple_sum q.p finSumFinEquiv _ (weighted q.spec h)).tsum_eq,
    mul_div_cancel_right₀ _ z.ne']

end
end MandelbrotArea.Factors.Separated
