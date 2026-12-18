module

public import MandelbrotArea.JuliaTargets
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
# Recurrent branches on finitely many target arcs

Each arc from zero to a postcritical point has a nontrivial
subcontinuum disjoint from the postcritical orbit. Choose one
outgoing branch per subcontinuum and follow these choices to
a directed cycle.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma finite_cycle {ι : Type} [Finite ι] (R : ι → ι → Prop)
    (t : ∀ x y z, R x y → R y z → R x z) (v : ∀ x, ∃ y, R x y) (x : ι) :
    ∃ y, R x y ∧ R y y := by
  choose F p using v
  let s (i : ℕ) := F^[i+1] x
  have q (i : ℕ) : R (s i) (s (i+1)) := by
    unfold s
    rw [iterate_succ_apply' F (i+1)]
    exact p _
  have d (i : ℕ) : R x (s i) := by
    induction i with
    | zero => exact p x
    | succ i ih => exact t _ _ _ ih (q _)
  have u (i j : ℕ) (l : i < j) : R (s i) (s j) := by
    induction j, l using Nat.le_induction with
    | base => exact q _
    | succ _ _ ih => exact t _ _ _ ih (q _)
  obtain ⟨i,j,a,b⟩ := Finite.exists_ne_map_eq_of_infinite s
  rcases lt_or_gt_of_ne a with m|m
  · exact ⟨_,d i,by simpa only [b] using u i j m⟩
  · exact ⟨_,d j,by simpa only [b] using u j i m⟩

public lemma Covers.right (a : Covers c U V n) (b : K ⊆ V) : Covers c U K n := by
  obtain ⟨A,w,l,v,t⟩ := a
  exact ⟨_,w,l,v,b.trans t⟩

public lemma Covers.hit (a : Covers c U V n) (m : x ∈ V) :
    ∃ z ∈ U, point c z n = x := by
  obtain ⟨_,_,l,_,t⟩ := a
  obtain ⟨z,b,g⟩ := t m
  exact ⟨z,l b,g⟩

@[expose] public def RegularPoint (c x : ℂ) :=
  ∃ p : ℂ, p ∉ post c ∧ ∃ n : ℕ, 0 < n ∧ point c p n = p ∧ ∃ i, point c x i = p

public theorem regular_targets (h : Recurrence.Nonrecurrent c) {T : Finset (Set ℂ)}
    (p : ∀ K ∈ T, Target c K) (v : ∀ x ∈ post c, ∃ K ∈ T, K ⊆ arc c 0 x) :
    ∀ K : ↥T, ∃ z ∈ K.val, RegularPoint c z := by
  let R (x y : ↥T) := ∃ n : ℕ, 0 < n ∧ Covers c x.val y.val n
  have u (x : ↥T) : ∃ y : ↥T, R x y := by
    obtain ⟨k,t,_⟩ := p _ x.property
    obtain ⟨z,m,n,q,f⟩ := k.branch t h
    obtain ⟨y,b,l⟩ := v z m
    exact ⟨⟨y,b⟩,n,q,f.right l⟩
  have r (x y z : ↥T) : R x y → R y z → R x z := by
    rintro ⟨i,p,a⟩ ⟨j,q,w⟩
    exact ⟨j+i,by omega,a.trans w⟩
  intro x
  obtain ⟨y,⟨j,_,A⟩,n,d,B⟩ := finite_cycle R r u x
  obtain ⟨_,t,l⟩ := p _ y.property
  obtain ⟨w,a,m⟩ := B.periodic t.nonempty h d
  obtain ⟨z,q,g⟩ := A.hit a
  exact ⟨z,q,w,fun e ↦ disjoint_left.mp l a ⟨e,n,d,m⟩,n,d,m,j,g⟩

end
end MandelbrotArea.Periods.Renorm.Julia
