module

public import MandelbrotArea.ParityCancellation
public import MandelbrotArea.ReciprocalPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An integral polynomial for the alternating zeta value

The last two variables are unrestricted integers. The other
variables range over the nonnegative integers. Each factor
is nonzero everywhere on this mixed lattice.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section

open MvPolynomial PolynomialGrid

variable {ι : Type} {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

public abbrev Point (ι : Type) := (ι → ℕ) × ℤ × ℤ
public abbrev Poly (ι : Type) := MvPolynomial (ι ⊕ Bool) ℤ

@[expose] public def atPoint (q : Poly ι) (x : Point ι) :=
  eval (Sum.elim (fun j ↦ (x.1 j:ℤ)) (fun b ↦ if b then x.2.2 else x.2.1)) q

@[expose] public def term (q : Poly ι) (x : Point ι) : ℝ := 1 / (atPoint q x:ℝ)

@[expose] public def twisted (q : Poly ι) (x : Point ι) := sign x.2.1 * term q x

variable [Fintype ι]

@[expose] public def poly (p : MvPolynomial ι ℤ) (i : ι) : Poly ι :=
  let t := rename Sum.inl p
  let k := X (Sum.inr false)
  let l := X (Sum.inr true)
  (X (Sum.inl i)+1) * (1+t^2 * ∏ j : ι, (X (Sum.inl j)+1)^2) *
    (((3*k+1)^2 - (6*t)^2) * (3*(k+2*l+1)+1))^2

public theorem formula (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) (k l : ℤ) :
    (atPoint (poly p i) (x,k,l):ℝ) = damping p i x *
      ((ray k^2 - (3*((2*evalZ p x : ℤ):ℝ))^2) * ray (k+2*l+1))^2 := by
  simp only [atPoint,poly,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat,eval_rename,
    eval_prod,eval_X,Sum.elim_inl,Sum.elim_inr,↓reduceIte,comp_def,Bool.false_eq_true]
  simp only [damping,volumeFactor,evalZ,ray]
  push_cast
  ring

public theorem positive (p : MvPolynomial ι ℤ) (i : ι) (x : Point ι) :
    1 ≤ atPoint (poly p i) x := by
  obtain ⟨x,k,l⟩ := x
  have a := damping_pos p i x
  have h := denominator (2*evalZ p x) k
  have v := ray_ne (k+2*l+1)
  have j : 0 < (atPoint (poly p i) (x,k,l):ℝ) := by
    rw [formula]
    exact mul_pos a (sq_pos_of_ne_zero (mul_ne_zero h v))
  have u : 0 < atPoint (poly p i) (x,k,l) := by exact_mod_cast j
  omega

public theorem reciprocal_eq (p : MvPolynomial ι ℤ) (i : ι) (x : ι → ℕ) (u : ℤ × ℤ) :
    term (poly p i) (x,u) = cell (evalZ p x) u / damping p i x := by
  obtain ⟨k,l⟩ := u
  rw [term,formula,cell,stripe,kernel]
  simp only [mul_pow,mul_inv,inv_pow,div_eq_mul_inv]
  ring

end
end MandelbrotArea.AlternatingZeta
