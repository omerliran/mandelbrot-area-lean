module

public import MandelbrotArea.ThetaInterpreter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact representation counts on the full nonnegative lattice

Every successful assignment at level n contributes once, as does
each failure of that level. The arithmetic correction depends only
on the free seed. Specializing the seed to the description of the
constructed template restores the target coefficient exactly.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth Term)
open PolynomialGrid (evalZ)

variable {α : Type} {n m : ℕ} {t : Template} {d : ℕ → ℕ → ℕ} {f : ℕ → ℕ}

@[expose] public def Counts (p : α → Prop) (n : ℕ) :=
  ∃ l : Finset α, (∀ x, x ∈ l ↔ p x) ∧ l.card = n

public theorem Template.rejected (t : Template) (n : ℕ) :
    Counts (t.Reject n) (misses t.seed n) := by
  classical
  let b := side (2+t.m) n
  let l := Finset.range (b^(2+t.m))
  let w := point (2+t.m) b
  let g := l.filter (fun j ↦ t.Reject n (w j))
  refine ⟨g.image w,fun x ↦ ?_,?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨j,e,rfl⟩
      exact (Finset.mem_filter.mp e).2
    · intro k
      obtain ⟨j,u,rfl⟩ := t.box n x k
      exact ⟨j,Finset.mem_filter.mpr ⟨u,k⟩,rfl⟩
  · have p : 0 < b := Nat.succ_pos _
    have a : Set.InjOn w g := (unique_digits p).mono (Finset.filter_subset _ _)
    rw [Finset.card_image_of_injOn a,t.enumerate]
    simp only [truth,Finset.sum_boole,Nat.cast_id]
    rfl

@[expose] public def Template.Pass (t : Template) (n : ℕ) (x : Fin (2+t.m) → ℕ) :=
  t.Accept t.seed x ∧ t.level t.seed x = n

public lemma Template.Spec.serial (h : t.Spec d) (n j : ℕ) :
    (∃ x, t.Pass n x ∧ x (first (1:Fin 2)) = j) ↔ j < d t.seed n := by
  rw [← (show (∃ y, t.Accept t.seed (join ![n,j] y)) ↔ j < d t.seed n from
    (h t.seed ![n,j]).1)]
  constructor
  · rintro ⟨x,⟨a,b⟩,e⟩
    rw [t.pass _ _ a] at b
    have v : join ![n,j] (x ∘ last) = x := by
      apply joined (m:=2) (n:=t.m)
      · rw [join_first]
        funext i
        fin_cases i
        · exact b.symm
        · exact e.symm
      · rw [join_last]
    exact ⟨_,v.symm ▸ a⟩
  · rintro ⟨y,v⟩
    exact ⟨_,⟨v,(t.pass _ _ v).trans (congrFun (join_first ![n,j] y) 0)⟩,
      congrFun (join_first ![n,j] y) 1⟩

public lemma Template.Spec.once (h : t.Spec d) {x y : Fin (2+t.m) → ℕ}
    (u : t.Pass n x) (v : t.Pass n y) (e : x (first (1:Fin 2)) = y (first (1:Fin 2))) :
    x = y := by
  have a : x ∘ first (m:=2) = y ∘ first := by
    funext i
    fin_cases i
    · exact (t.pass _ _ u.1).symm.trans (u.2.trans (v.2.symm.trans (t.pass _ _ v.1)))
    · exact e
  have r : join (x ∘ first (m:=2)) (x ∘ last) = x :=
    joined (join_first _ _) (join_last _ _)
  have s : join (x ∘ first (m:=2)) (y ∘ last) = y :=
    joined ((join_first _ _).trans a) (join_last _ _)
  exact joined a ((h _ _).2 _ _ (by rw [r]; exact u.1) (by rw [s]; exact v.1))

public theorem Template.Spec.passed (h : t.Spec d) (n : ℕ) :
    Counts (t.Pass n) (d t.seed n) := by
  classical
  choose x a b using fun j : Fin (d t.seed n) ↦ (h.serial n j.val).mpr j.isLt
  have u : Injective x := by
    intro i j e
    exact Fin.ext ((b i).symm.trans ((congrArg (fun z ↦ z (first (1:Fin 2))) e).trans (b j)))
  refine ⟨Finset.univ.image x,fun y ↦ ?_,by rw [Finset.card_image_of_injective _ u]; simp⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact a j
  · intro m
    let j := y (first (1:Fin 2))
    have q : j < d t.seed n := (h.serial n j).mp ⟨y,m,rfl⟩
    exact ⟨⟨j,q⟩,Finset.mem_univ _,h.once (a _) m (b _)⟩

public theorem Template.Spec.total (h : t.Spec d) (n : ℕ) :
    Counts (fun x ↦ t.level t.seed x = n) (d t.seed n + misses t.seed n) := by
  classical
  obtain ⟨l,a,b⟩ := h.passed n
  obtain ⟨r,u,v⟩ := t.rejected n
  have e : Disjoint l r := Finset.disjoint_left.mpr fun x i j ↦
    ((u x).mp j).1 ((a x).mp i).1
  refine ⟨l ∪ r,fun x ↦ ?_,by rw [Finset.card_union_of_disjoint e,b,v]⟩
  rw [Finset.mem_union,a,u,Pass,Reject]
  by_cases z : t.Accept t.seed x <;> simp [z]

@[expose] public def Room (f : ℕ → ℕ) := ∀ n ≥ 3, 2^(n-3) ≤ f n

public theorem exact_levels (p : Term f) (h : Room f) (n : ℕ) :
    Counts (fun x ↦ (diagonal p).level (diagonal p).seed x = n) (f n) := by
  have k := (diagonal_spec p).total n
  have u : misses (diagonal p).seed n ≤ f n := by
    rcases lt_or_ge n 3 with a|a
    · rw [misses_zero _ a]
      exact Nat.zero_le _
    · exact (misses_bound _ _).trans (h n a)
  rwa [quota,Nat.sub_add_cancel u] at k

end
end MandelbrotArea.LatticeTheta
