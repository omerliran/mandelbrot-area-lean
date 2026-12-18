module

public import MandelbrotArea.FactorRegisters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Weighted solutions as a sum of products of quadratic factors
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open PolynomialGrid
namespace Register

variable {α : Type} {n : ℕ} (p : MvPolynomial α ℤ) (j : α ≃ Fin n) (i : α)
variable {a : ℝ}

@[expose] public def base (u : Dim p n → ℕ) := u (loc p j i)+1

public theorem valid (h : HasSum (PolynomialGrid.weight p i) a) :
    HasSum (select (unitWeight (base p j i)) (rows p j).diff) a := by
  have missing (u : Dim p n → ℕ) (b : u ∉ Set.range (write p j)) :
      select (unitWeight (base p j i)) (rows p j).diff u = 0 := by
    rw [select]
    exact ite_eq_right (fun e ↦ b ⟨_,((spec p j u).mp e).2⟩)
  rw [← (show LeftInverse (read p j) (write p j) from inverse p j).injective.hasSum_iff
    missing]
  refine h.congr_fun fun x ↦ ?_
  have u : base p j i (write p j x) = x i+1 :=
    congrArg (fun y : α → ℕ ↦ y i + 1) (inverse p j x)
  simp only [comp_apply,select,spec,inverse,and_true,unitWeight,u,Nat.cast_add,Nat.cast_one,PolynomialGrid.weight]

@[expose] public def count (p : MvPolynomial α ℤ) (n : ℕ) := repeats (Dim p n) 8

@[expose] public def zeta (p : MvPolynomial α ℤ) (j : α ≃ Fin n) (i : α) :=
  expand (unitWeight (base p j i)) (rows p j).diff (count p n)

set_option maxHeartbeats 1200000 in
public theorem zeta_sum (h : HasSum (PolynomialGrid.weight p i) a) :
    HasSum (zeta p j i) (a * scale (count p n) (rows p j).rows.length) := by
  have s := valid p j i h
  have v : 0 < count p n := by unfold count repeats; omega
  have a : Summable (charge (unitWeight (base p j i)) (rows p j).diff (count p n)) :=
    bounded_charge (controlled p j) (b:=base p j i) (fun _ ↦ Nat.succ_pos _) s.summable
  have y := expansion v a s
  rw [Fintype.card_fin] at y
  exact y

@[expose] public def value :=
  (∑' u, zeta p j i u) / scale (count p n) (rows p j).rows.length

public theorem evaluate (h : HasSum (PolynomialGrid.weight p i) a) : value p j i = a := by
  rw [value,(zeta_sum p j i h).tsum_eq,mul_div_cancel_right₀ _ (scale_pos _ _).ne']

public lemma factor (t : ℤ) (k : ℕ) :
    OddKernel.kernel t k = 1/((2*k+1:ℝ) + 2*t) * (1/((2*k+1:ℝ)-2*t)) := by
  rw [OddKernel.kernel,one_div_mul_one_div,
    show (2*(k:ℝ)+1)^2-4*(t:ℝ)^2 = (2*k+1+2*t)*(2*k+1-2*t) by ring]

end Register

end
end MandelbrotArea.Factors
