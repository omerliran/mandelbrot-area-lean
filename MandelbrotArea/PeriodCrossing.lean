module

public import MandelbrotArea.ContactPaths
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Incompatible periods force a low-period contact

A square of translates is supplied by four points of the critical
orbit. A pair of disjoint sides would force each of them through the
same one-point intersection on the opposite pair of sides.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Julia

public theorem cross (a : Family (body c) A) (u : IsPreconnected A)
    (b : Family (body c) B) (v : IsPreconnected B)
    (d : Family (body c) D) (w : IsPreconnected D)
    (k : Family (body c) K) (h : IsPreconnected K)
    (p : (A ∩ D).Nonempty) (t : (B ∩ D).Nonempty)
    (y : (A ∩ K).Nonempty) (j : (B ∩ K).Nonempty)
    (s : (A ∩ B).Subsingleton) : (D ∩ K).Nonempty := by
  by_contra e
  have bridge (S T : Set ℂ) (f : Family (body c) S) (g : IsPreconnected S)
      (l : Family (body c) T) (r : IsPreconnected T)
      (q : (A ∩ S).Nonempty) (m : (B ∩ S).Nonempty)
      (n : (A ∩ T).Nonempty) (o : (B ∩ T).Nonempty)
      (z : ¬ (S ∩ T).Nonempty) : ∃ x ∈ T, x ∈ A ∩ B := by
    obtain ⟨x,xA,xS⟩ := q
    obtain ⟨y,yB,yS⟩ := m
    obtain ⟨i,iA,iT⟩ := n
    obtain ⟨j,jB,jT⟩ := o
    have H := (u.union x xA xS g).union y (.inr yS) yB v
    have F := l.inter r ((a.union f).union b) H
    have V : T ∩ (A ∪ S ∪ B) ⊆ A ∪ B := by
      rintro x ⟨t,(p|m)|q⟩
      · exact .inl p
      · exact (z ⟨x,m,t⟩).elim
      exact .inr q
    obtain ⟨x,⟨e,_⟩,r,t⟩ := isPreconnected_closed_iff.mp F A B a.finite.isClosed b.finite.isClosed V
      ⟨i,⟨iT,.inl (.inl iA)⟩,iA⟩ ⟨j,⟨jT,.inr jB⟩,jB⟩
    exact ⟨x,e,r,t⟩
  obtain ⟨x,r,i⟩ := bridge D K d w k h p t y j e
  obtain ⟨z,o,l⟩ := bridge K D k h d w y j p t (by rwa [inter_comm])
  exact e ⟨z,o,(s i l) ▸ r⟩

public theorem not_divides (s : Level c q U V) (t : Level c n P Q)
    (l : q < n) (a : ¬ q ∣ n) :
    ∃ x ∈ filled ((quad c)^[n]) P, point c x q = x := by
  have i := Nat.mod_lt n s.pos
  have p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero a)
  have A : (quad c)^[n] 0 ∈ filled ((quad c)^[n]) P := Level.advance t.critical
  have B : (quad c)^[q] 0 ∈ filled ((quad c)^[q]) U := Level.advance s.critical
  have d : (quad c)^[n+q] 0 ∈ tile c q U (n%q) := by
    rw [iterate_add_apply]
    exact push B n
  have j : (quad c)^[n+q] 0 ∈ tile c n P q := by
    rw [add_comm,iterate_add_apply]
    exact ⟨_,A,rfl⟩
  obtain ⟨x,u,v⟩ := cross (central s) s.connected.2 (tile_family s i.le) (tile_conn s _).2
    (central t) t.connected.2 (tile_family t l.le) (tile_conn t _).2
    ⟨0,s.critical,t.critical⟩ ⟨_,s.visit n,A⟩ ⟨_,B,0,t.critical,rfl⟩ ⟨_,d,j⟩ (s.thin _ p i)
  exact ⟨x,u,contact_period t s.pos l u v⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
