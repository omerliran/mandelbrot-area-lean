module

public import MandelbrotArea.CubicCones
public import MandelbrotArea.Horn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Horn parameters for a pair of cubic inverses

A cone contributes a monomial times one factorial hypergeometric
function in three arguments. The list entries encode affine linear
forms in the three independent indices.
-/

open Filter Metric Function MeasureTheory Finset MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace ProductSeries

open Horn (fac fac_ne)

@[expose] public def top (h g d m : ℕ) : List Horn.Row :=
  [⟨h+3*d,2,3,3⟩,⟨g+2*m,2,3,4⟩]

@[expose] public def bottom (h d m : ℕ) : List Horn.Row :=
  [⟨h+2*d,1,2,2⟩,⟨h+2*d+1,1,2,2⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨d,0,1,1⟩,⟨m,1,0,2⟩]

@[expose] public def value (h g d m : ℕ) (x y X Y : ℂ) : ℂ :=
  y^d*X^m*Horn.value (top h g d m) (bottom h d m) (x*X) (y*Y) (y*X^2)

public lemma factorial_choose (n k : ℕ) :
    ((n+k).choose k : ℂ) = fac (n+k)/(fac n * fac k) := by
  rw [eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _)),mul_comm (fac n),← mul_assoc]
  have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
  rw [Nat.add_sub_cancel] at e
  unfold fac
  exact_mod_cast e

public lemma term_fac {h n i j : ℕ} (x y : ℂ) (l : h+i+2*j=n) :
    term x y h n j = fac (n+i+j) / (fac n * fac i * fac j) * x^i * y^j := by
  rw [term,ite_eq_left (by omega : h+2*j ≤ n),
    show n-h-j = i+j by omega,Nat.add_sub_cancel,factorial_choose,factorial_choose,
    Nat.add_assoc]
  have a := fac_ne (i+j)
  have b := fac_ne i
  have c := fac_ne n
  have d := fac_ne j
  field_simp

private lemma ratio {h g d m : ℕ} (t : h+2*d=g+m) (i j l : ℕ) :
    let n := h + 2*d + i + 2*j + 2*l
    Horn.coeff (top h g d m) (bottom h d m) (i,j,l) =
    fac (n+i+(j+l+d)) * fac (n+(i+2*l+m)+j) /
      (fac n * fac (n+1) * fac i * fac j * fac (j+l+d) * fac (i+2*l+m)) := by
  dsimp only
  simp only [Horn.coeff,Horn.product,top,bottom,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Horn.Row.eval,zero_add,one_mul,zero_mul,add_zero,mul_one]
  have a : h+3*d+2*i+3*j+3*l = h+2*d+i+2*j+2*l+i+(j+l+d) := by omega
  have b : g+2*m+2*i+3*j+4*l = h+2*d+i+2*j+2*l+(i+2*l+m)+j := by omega
  have c : h+2*d+1+i+2*j+2*l = h+2*d+i+2*j+2*l+1 := by omega
  rw [a,b,c,show d+j+l = j+l+d by omega,show m+i+2*l = i+2*l+m by omega]
  simp only [mul_assoc]

public theorem cone_term {h g d m : ℕ} (t : h+2*d=g+m) (x y X Y : ℂ) (w : Triple) :
    cell x y X Y h g (side h d w) =
    y^d*X^m*Horn.term (top h g d m) (bottom h d m) (x*X) (y*Y) (y*X^2) w := by
  rcases w with ⟨i,j,l⟩
  let n := h+2*d+i+2*j+2*l
  change term x y h n (j+l+d)*term X Y g n j / (n+1:ℂ) = _
  have a : h+i+2*(j+l+d)=n := by unfold n; omega
  have b : g+(i+2*l+m)+2*j=n := by unfold n; omega
  rw [term_fac x y a,term_fac X Y b,Horn.term,ratio t]
  dsimp only
  rw [← show n=h+2*d+i+2*j+2*l from rfl,Horn.fac_succ]
  have nk : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [pow_add,mul_pow,pow_mul]
  field_simp [fac_ne,nk]

public theorem cone_value {h g d m : ℕ} (t : h+2*d=g+m) (x y X Y : ℂ) :
    (∑' z, cell x y X Y h g (side h d z)) = value h g d m x y X Y := by
  simp_rw [cone_term t]
  rw [tsum_mul_left]
  rfl

end ProductSeries

end
end MandelbrotArea.Three
