module

public import MandelbrotArea.UnitBackground
public import MandelbrotArea.OrdinaryPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The positive polynomial with a unit background

There is no predicate restricting the range of any coordinate. The
test polynomial appears only as an argument of ring operations.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open OrdinaryZeta PolynomialGrid MvPolynomial
variable {ι : Type} [Fintype ι] {J : ℤ}

section
variable {A : Type} [CommRing A]

@[expose] public def expr (J p b r : A) (u : Fin 10 → A) :=
  let t := mode J b r
  let h := high J b r
  let z := low J b r
  fee p h z * five (p*h) (amp p h z) (u 0) (u 1) (u 2) (u 3) (u 4) *
    five t (lift t) (u 5) (u 6) (u 7) (u 8) (u 9)

public lemma mapped {B : Type} [CommRing B] (φ : A →+* B)
    (J p b r : A) (u : Fin 10 → A) :
    φ (expr J p b r u) = expr (φ J) (φ p) (φ b) (φ r) (φ ∘ u) := by
  simp only [expr,five,OrdinaryZeta.factor,fee,amp,mode,ratio,high,low,lift,comp_apply,
    map_mul,map_add,map_pow,map_one,map_ofNat,map_natCast,map_sub,map_prod]
end

public lemma cast_expr (J p b r : ℤ) (q : Ten) :
    ((expr J p b r (fun j ↦ (extra.symm q j:ℤ)):ℤ):ℝ) = run J p b r q := by
  rw [expr,Int.cast_mul,Int.cast_mul,five_value,five_value]
  rfl

@[expose] public def polynomial (J : ℤ) (p : MvPolynomial ι ℤ) (i : ι) :
    MvPolynomial (ι ⊕ Fin 10) ℤ :=
  expr (C J) (rename Sum.inl p) (X (Sum.inl i)+1)
    (∏ k : ι, (X (Sum.inl k)+1)*(X (Sum.inl k)+2)) (fun k ↦ X (Sum.inr k))

variable (p : MvPolynomial ι ℤ) (i : ι)

public lemma at_site (x : ι → ℕ) (q : Ten) :
    (evalZ (polynomial J p i) (split.symm (x,q)):ℝ) =
      run J (evalZ p x) (x i+1) (quota x) q := by
  have a (j : ι) : split.symm (x,q) (.inl j) = x j := rfl
  have b (k : Fin 10) : split.symm (x,q) (.inr k) = extra.symm q k := rfl
  rw [← cast_expr]
  simp only [evalZ,polynomial,mapped,eval_rename,eval_prod,map_add,map_one,map_mul,
    eval_X,eval_C,map_ofNat,comp_def,a,b,quota]

public theorem positive (j : 0 < J) (u : ι ⊕ Fin 10 → ℕ) : 1 ≤ evalZ (polynomial J p i) u := by
  obtain ⟨⟨x,q⟩,rfl⟩ := split.symm.surjective u
  have a : (0:ℝ) < evalZ (polynomial J p i) (split.symm (x,q)) := by
    rw [at_site]
    exact run_pos j (by positivity) (quota_pos x) _ _
  have l : (0:ℤ) < evalZ (polynomial J p i) (split.symm (x,q)) := by exact_mod_cast a
  omega

public lemma each (j : 0 < J) (x : ι → ℕ) :
    HasSum (fun q ↦ coefficient (polynomial J p i) (split.symm (x,q)))
      (unit^2 * J * (1/(quota x:ℝ) + PolynomialGrid.weight p i x)) := by
  simp only [coefficient,at_site,PolynomialGrid.weight]
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
    select j (by positivity : 0 < (x i:ℤ)+1) (quota_pos x) (evalZ p x)

end
end MandelbrotArea.PureZeta
