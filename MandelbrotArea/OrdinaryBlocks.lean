module

public import MandelbrotArea.OrdinarySelector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A universal ten-variable polynomial

The formulas are ring operations with integer coefficients. This
allows the same definition to construct a multivariate polynomial
and to evaluate it on the integer lattice.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


@[expose] public def extra : (Fin 10 → ℕ) ≃ Ten where
  toFun x := (((x 0,x 1),((x 2,x 3),x 4)),((x 5,x 6),((x 7,x 8),x 9)))
  invFun z :=
    ![z.1.1.1,z.1.1.2,z.1.2.1.1,z.1.2.1.2,z.1.2.2,
      z.2.1.1,z.2.1.2,z.2.2.1.1,z.2.2.1.2,z.2.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

section
variable {A : Type} [CommRing A]

@[expose] public def factor (x : A) : A :=
  ∏ k ∈ Finset.range 163, (9*x+161+9*k)

@[expose] public def five (t L a b c d e : A) :=
  factor a * factor b *
    ((2*(c+d+e+1-L*(a-b))+1)^2-4*t^2)^2

@[expose] public def ten (p b r : A) (u : Fin 10 → A) :=
  let e := gain r
  let z := b*e
  charge p z e * five (p*span z e) (amplitude p z e) (u 0) (u 1) (u 2) (u 3) (u 4) *
    five 1 (3*r) (u 5) (u 6) (u 7) (u 8) (u 9)

public lemma map_ten {B : Type} [CommRing B] (φ : A →+* B)
    (p b r : A) (u : Fin 10 → A) :
    φ (ten p b r u) = ten (φ p) (φ b) (φ r) (φ ∘ u) := by
  simp only [ten,five,factor,charge,gain,amplitude,span,bias,comp_apply,
    map_mul,map_add,map_pow,map_one,map_ofNat,map_natCast,map_sub,map_prod]
end

public lemma five_value (t L : ℤ) (a b c d e : ℕ) :
    ((five t L (a:ℤ) b c d e:ℤ):ℝ) = block t L ((a,b),((c,d),e)) := by
  simp only [five,factor,block,row,strip,delta,y,gap,size]
  push_cast
  rfl

public lemma ten_value (p b r : ℤ) (q : Ten) :
    ((ten p b r (fun j ↦ (extra.symm q j:ℤ)):ℤ):ℝ) = output p b r q := by
  rw [ten,Int.cast_mul,Int.cast_mul,five_value,five_value]
  rfl

end
end MandelbrotArea.OrdinaryZeta
