module

public import MandelbrotArea.QuarticDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Constructing a polynomial with a checked degree bound

The coefficient ring is the integers. The loss of a quadratic gate is
computed with natural numbers but compiled as an ordinary square.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

open MvPolynomial PolynomialGrid
variable {α β : Type} {f g a c : (α → ℕ) → ℕ}

public structure Form (n : ℕ) (f : (α → ℕ) → ℕ) where
  p : MvPolynomial α ℤ
  degree : p.totalDegree ≤ n
  value : ∀ x, evalZ p x = (f x : ℤ)

namespace Form

@[expose] public def lit (a : ℕ) (n : ℕ) : Form n (fun _ : α → ℕ ↦ a) :=
  ⟨C (a:ℤ),by rw [totalDegree_C]; exact Nat.zero_le _,fun _ ↦ by simp [evalZ]⟩

@[expose] public def var (i : α) : Form 1 (fun x ↦ x i) :=
  ⟨X i,by simp,fun _ ↦ by simp [evalZ]⟩

@[expose] public def raise (a : Form m f) (u : m ≤ n) : Form n f :=
  ⟨a.p,a.degree.trans u,a.value⟩

@[expose] public def plus (a : Form n f) (b : Form n g) :
    Form n (fun x ↦ f x + g x) :=
  ⟨a.p+b.p,(totalDegree_add _ _).trans (max_le a.degree b.degree),fun x ↦ by
    rw [Nat.cast_add,← a.value,← b.value]; exact map_add _ _ _⟩

@[expose] public def times (a : Form m f) (b : Form n g) :
    Form (m+n) (fun x ↦ f x * g x) :=
  ⟨a.p*b.p,(totalDegree_mul _ _).trans (Nat.add_le_add a.degree b.degree),fun x ↦ by
    rw [Nat.cast_mul,← a.value,← b.value]; exact map_mul _ _ _⟩

@[expose] public def test (b : Form 2 a) (d : Form 2 c) (i : Form 1 f) (j : Form 1 g) :
    Form 4 (fun x ↦ loss (a x) (c x) (f x) (g x)) := by
  let A := b.plus d
  let T := i.times j
  refine ⟨(A.p-T.p)^2,?_,fun x ↦ ?_⟩
  · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
      ((totalDegree_sub _ _).trans (max_le A.degree T.degree)))
  have u := A.value x
  have v := T.value x
  rw [Nat.cast_add] at u
  rw [Nat.cast_mul] at v
  rw [loss_int,← u,← v]
  simp only [evalZ,map_pow,map_sub]

@[expose] public def check (b : Form 2 a) (i : Form 1 f) (j : Form 1 g) :
    Form 4 (fun x ↦ loss (a x) 0 (f x) (g x)) :=
  test b (lit 0 2) i j

@[expose] public def sum (s : Finset β) {F : β → (α → ℕ) → ℕ} (a : ∀ i, Form n (F i)) :
    Form n (fun x ↦ ∑ i ∈ s, F i x) := by
  refine ⟨∑ i ∈ s, (a i).p,totalDegree_finsetSum_le fun i _ ↦ (a i).degree,fun x ↦ ?_⟩
  rw [Nat.cast_sum]
  have e : evalZ (∑ i ∈ s, (a i).p) x = ∑ i ∈ s, evalZ (a i).p x := by
    simp only [evalZ,map_sum]
  rw [e]
  exact Finset.sum_congr rfl fun i _ ↦ (a i).value _

@[expose] public def list (s : List β) {F : β → (α → ℕ) → ℕ} (a : ∀ i, Form n (F i)) :
    Form n (fun x ↦ (s.map (fun i ↦ F i x)).sum) :=
  match s with
  | [] => lit 0 n
  | i::l => (a i).plus (list l a)

end Form

end
end MandelbrotArea.LatticeTheta.Quartic
