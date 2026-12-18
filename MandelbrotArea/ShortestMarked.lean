module

public import MandelbrotArea.MarkedWalks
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
# Distinct vertices on a shortest loop

A segment whose endpoints agree on all labels can be removed.
If instead its endpoints agree after a change of sign, the segment
itself is a loop.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι α : Type} {n m k i j : ℕ} {u v w : α}

namespace Marking
variable (s : Marking ι α) {f : ℕ → α}

public lemma skip (h : s.walk f n) (e : s.all (f n) (s.flip (f 0))) (l : i < j)
    (d : j < n) (b : s.all (f i) (f j)) : s.loop (i+(n-j)) := by
  let g := fun k : ℕ ↦ if k ≤ i then f k else f (j+(k-i))
  have u (k) (p : k ≤ i) : g k = f k := ite_eq_left p
  have v (k) (p : i < k) : g k = f (j+(k-i)) := ite_eq_right p.not_ge
  refine ⟨g,?_,by rwa [u 0 (by omega),v (i+(n-j)) (by omega),show j+(i+(n-j)-i)=n by omega]⟩
  intro k t
  rcases lt_trichotomy k i with w|rfl|w
  · rw [u _ w.le,u _ w]
    exact h _ (by omega)
  · rw [u _ le_rfl,v _ (by omega),show k+1-k=1 by omega]
    obtain ⟨a,q⟩ := h j d
    exact ⟨a,fun z g ↦ (s.eqv z).trans (b z) (q z g)⟩
  rw [v _ w,v _ (by omega),show j+(k+1-i)=j+(k-i)+1 by omega]
  exact h _ (by omega)

public lemma cut (h : s.walk f n) (l : i < j) (d : j < n)
    (b : s.all (f j) (s.flip (f i))) : s.loop (j-i) := by
  refine ⟨fun k ↦ f (i+k),fun k t ↦ h _ (by omega),?_⟩
  simpa only [Nat.add_sub_of_le l.le,Nat.add_zero] using b

@[expose] public def apart (u v : α) :=
  ¬ s.all u v ∧ ¬ s.all v u ∧ ¬ s.all u (s.flip v) ∧ ¬ s.all v (s.flip u)

public theorem distinct [Fintype ι] (flip : Involutive s.flip) (a : ∃ u, s.joins u (s.flip u)) :
    ∃ g : ι → α, ∀ i j, i ≠ j → s.apart (g i) (g j) := by
  classical
  obtain ⟨u,f,n,q,h,d⟩ := a
  have b : ∃ n, s.loop n := ⟨n,f,q,by rw [h,d]; exact fun i ↦ (s.eqv i).refl _⟩
  let N := Nat.find b
  have v : s.loop N := Nat.find_spec b
  have y := s.lower v
  obtain ⟨F,l,m⟩ := v
  have k (i j : ℕ) (w : i < j) (t : j < N) :
      ¬ s.all (F i) (F j) ∧ ¬ s.all (F j) (s.flip (F i)) := by
    constructor
    · intro E
      have r : N ≤ i+(N-j) := Nat.find_min' b (s.skip l m w t E)
      omega
    · intro E
      have r : N ≤ j-i := Nat.find_min' b (s.cut l w t E)
      omega
  let G := Fintype.equivFin ι
  refine ⟨fun i ↦ F (G i).val,fun i j r ↦ ?_⟩
  have D : (G i).val ≠ (G j).val := fun g ↦ r (G.injective (Fin.ext g))
  have I := (G i).isLt.trans_le y
  have J := (G j).isLt.trans_le y
  have p (i j : ℕ) (t : i < j) (u : j < N) :
      ¬s.all (F i) (F j) ∧ ¬s.all (F j) (s.flip (F i)) := k _ _ t u
  rcases lt_or_gt_of_ne D with a|a
  · obtain ⟨e,g⟩ := p _ _ a J
    refine ⟨e,fun r ↦ e (fun z ↦ (s.eqv z).symm (r z)),?_,g⟩
    intro r
    apply g
    intro z
    simpa only [flip _] using (s.eqv z).symm (s.turn z _ _ (r z))
  obtain ⟨e,g⟩ := p _ _ a I
  refine ⟨fun r ↦ e (fun z ↦ (s.eqv z).symm (r z)),e,g,?_⟩
  intro r
  apply g
  intro z
  simpa only [flip _] using (s.eqv z).symm (s.turn z _ _ (r z))

end Marking

end
end MandelbrotArea.Periods.Renorm.Separation
