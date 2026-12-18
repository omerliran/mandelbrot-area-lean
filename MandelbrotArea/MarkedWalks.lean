module

public import MandelbrotArea.LevelExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A counting lemma for a loop with a sign change

Each edge preserves a prescribed equivalence relation for all but
one label. A change of sheet at the end therefore needs at least as
many edges as labels. A shortest such loop admits no shortcut, even
if the shortcut changes sheets.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι α : Type} {n m k i j : ℕ} {u v w : α}

public structure Marking (ι α : Type) where
  flip : α → α
  rel : ι → α → α → Prop
  eqv : ∀ i, Equivalence (rel i)
  turn : ∀ i u v, rel i u v → rel i (flip u) (flip v)
  separate : ∀ i u, ¬rel i u (flip u)

namespace Marking
variable (s : Marking ι α)

@[expose] public def all (u v : α) := ∀ i, s.rel i u v
@[expose] public def edge (u v : α) := ∃ i, ∀ j, j ≠ i → s.rel j u v
@[expose] public def walk (f : ℕ → α) (n : ℕ) := ∀ i < n, s.edge (f i) (f (i+1))
@[expose] public def joins (u v : α) := ∃ (f : ℕ → α) (n : ℕ), s.walk f n ∧ f 0 = u ∧ f n = v
@[expose] public def loop (n : ℕ) := ∃ f, s.walk f n ∧ s.all (f n) (s.flip (f 0))

public lemma single (h : s.edge u v) : s.joins u v := by
  refine ⟨fun n ↦ if n = 0 then u else v,1,?_,rfl,rfl⟩
  intro i z
  have : i = 0 := by omega
  simpa [this] using h

public lemma concat (a : s.joins u v) (b : s.joins v w) : s.joins u w := by
  obtain ⟨f,n,h,rfl,e⟩ := a
  obtain ⟨g,m,p,c,rfl⟩ := b
  let t := fun k ↦ if k ≤ n then f k else g (k-n)
  have l (k) (x : k ≤ n) : t k = f k := ite_eq_left x
  have r (k) (x : n ≤ k) : t k = g (k-n) := by
    rcases x.eq_or_lt with rfl|y
    · simp [t,e,c]
    exact ite_eq_right y.not_ge
  refine ⟨t,n+m,?_,l 0 (Nat.zero_le _),by rw [r _ (by omega),Nat.add_sub_cancel_left]⟩
  intro i a
  by_cases b : i < n
  · rw [l _ b.le,l _ (by omega)]
    exact h _ b
  rw [r _ (by omega),r _ (by omega),show i+1-n=i-n+1 by omega]
  exact p _ (by omega)

public lemma lower [Fintype ι] (l : s.loop n) : Fintype.card ι ≤ n := by
  classical
  obtain ⟨f,h,t⟩ := l
  choose a m using fun i : Fin n ↦ h _ i.isLt
  have r : Surjective a := by
    intro b
    by_contra w
    have u : ∀ j ≤ n, s.rel b (f 0) (f j) := by
      intro j y
      induction j with
      | zero => exact (s.eqv b).refl _
      | succ j ih =>
        exact (s.eqv b).trans (ih (by omega)) (m ⟨j,y⟩ b (fun e ↦ w ⟨_,e.symm⟩))
    exact s.separate b _ ((s.eqv b).trans (u n le_rfl) (t b))
  simpa using Fintype.card_le_of_surjective a r

end Marking

end
end MandelbrotArea.Periods.Renorm.Separation
