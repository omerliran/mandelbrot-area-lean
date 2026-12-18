module

public import MandelbrotArea.LauricellaConstants
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials with continuous coefficients preserving algebraic points
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

@[expose] public def Scalar (S : Set ℂ) (f : ℂ → ℂ) :=
  ∀ x ∈ S, ContinuousAt f x ∧ (x ∈ K → f x ∈ K)

public lemma scalar_id (S : Set ℂ) : Scalar S (fun x ↦ x) :=
  fun _ _ ↦ ⟨continuousAt_id, id⟩

public lemma scalar_const (S : Set ℂ) (p : z ∈ K) : Scalar S (fun _ ↦ z) :=
  fun _ _ ↦ ⟨continuousAt_const, fun _ ↦ p⟩

public lemma Scalar.mul (p : Scalar S f) (q : Scalar S g) : Scalar S (fun x ↦ f x * g x) :=
  fun x e ↦ ⟨(p x e).1.mul (q x e).1,fun h ↦ K.mul_mem ((p x e).2 h) ((q x e).2 h)⟩

public lemma Scalar.inv (p : Scalar S f) (q : ∀ x ∈ S, f x ≠ 0) :
    Scalar S (fun x ↦ (f x)⁻¹) :=
  fun x e ↦ ⟨(p x e).1.inv₀ (q x e),fun h ↦ K.inv_mem ((p x e).2 h)⟩

@[expose] public def Poly (S : Set ℂ) (P : ℂ → ℂ → ℂ → ℂ) :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (C : ι → ℂ → ℂ),
    (∀ i, Scalar S (C i)) ∧ ∀ x z v, P x z v = ∑ i, C i x * z^a i * v^b i

public lemma poly_oneTerm (a b : ℕ) (p : Scalar S f) :
    Poly S (fun x z v ↦ f x * z^a * v^b) :=
  ⟨Unit,inferInstance,fun _ ↦ a,fun _ ↦ b,fun _ ↦ f,fun _ ↦ p,by simp⟩

public lemma poly_scalar (p : Scalar S f) : Poly S (fun x _ _ ↦ f x) := by
  simpa using poly_oneTerm 0 0 p

public lemma poly_const (S : Set ℂ) (p : w ∈ K) : Poly S (fun _ _ _ ↦ w) :=
  poly_scalar (scalar_const S p)

public lemma poly_base (S : Set ℂ) : Poly S (fun _ z _ ↦ z) := by
  simpa using poly_oneTerm 1 0 (scalar_const S (K.one_mem))

public lemma poly_var (S : Set ℂ) : Poly S (fun _ _ v ↦ v) := by
  simpa using poly_oneTerm 0 1 (scalar_const S (K.one_mem))

public lemma Poly.add (p : Poly S P) (q : Poly S Q) :
    Poly S (fun x z v ↦ P x z v + Q x z v) := by
  obtain ⟨I,_,a,b,C,g,e⟩ := p
  obtain ⟨J,_,u,t,D,h,r⟩ := q
  refine ⟨I ⊕ J,inferInstance,Sum.elim a u,Sum.elim b t,Sum.elim C D,?_,?_⟩
  · rintro (i|j)
    · exact g i
    · exact h j
  · simp [e,r,Fintype.sum_sum_type]

public lemma Poly.mul (p : Poly S P) (q : Poly S Q) :
    Poly S (fun x z v ↦ P x z v * Q x z v) := by
  obtain ⟨I,_,a,b,C,g,e⟩ := p
  obtain ⟨J,_,u,t,D,h,r⟩ := q
  refine ⟨I × J,inferInstance,fun ij ↦ a ij.1 + u ij.2, fun ij ↦ b ij.1 + t ij.2,
    fun ij x ↦ C ij.1 x * D ij.2 x,fun ij ↦ (g ij.1).mul (h ij.2),?_⟩
  intro x z v
  simp only [e,r,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [pow_add]; ring

public lemma Poly.pow (p : Poly S P) (m : ℕ) :
    Poly S (fun x z v ↦ P x z v ^ m) := by
  induction m with
  | zero => simpa using poly_const S K.one_mem
  | succ m ih => simpa only [pow_succ] using ih.mul p

public lemma poly_sum {I : Type} (s : Finset I) {R : I → ℂ → ℂ → ℂ → ℂ}
    (p : ∀ i ∈ s, Poly S (R i)) : Poly S (fun x z v ↦ ∑ i ∈ s, R i x z v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_const S K.zero_mem
  | @insert i s e ih =>
    simpa only [Finset.sum_insert e] using (p i (Finset.mem_insert_self _ _)).add
      (ih fun j g ↦ p j (Finset.mem_insert_of_mem g))

public lemma Poly.comp (p : Poly S P) (q : Poly S Q) :
    Poly S (fun x z v ↦ P x z (Q x z v)) := by
  obtain ⟨I,_,a,b,C,g,e⟩ := p
  simp_rw [e]
  exact poly_sum _ fun i _ ↦ ((poly_scalar (g i)).mul ((poly_base S).pow _)).mul (q.pow _)

end
end MandelbrotArea.Lauricella
