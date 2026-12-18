module

public import MandelbrotArea.HullPeak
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
# Finite unions retain the no-hole property

The hull outside the union is open. Its whole boundary must be
accessible from outside the hull, since a point of the union
interior to the hull is interior to one of the tested sets.
A single boundary patch now gives a contradiction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

public inductive Family (H : Set ℂ) : Set ℂ → Prop
  | single {A : Set ℂ} : Tested A H → Family H A
  | union {A B : Set ℂ} : Family H A → Family H B → Family H (A ∪ B)

namespace Family

variable (s : Family H S)

include s

public lemma finite : IsCompact S := by
  induction s with
  | single a => exact a.compact
  | union _ _ a b => exact a.union b

public lemma sub : S ⊆ H := by
  induction s with
  | single a => exact a.sub
  | union _ _ a b => exact union_subset a b

public lemma thick (a : x ∈ S) (h : x ∈ interior H) : x ∈ interior S := by
  induction s with
  | single t => exact t.thick a h
  | union _ _ t u =>
    exact a.elim (fun v ↦ interior_mono subset_union_left (t v))
      (fun v ↦ interior_mono subset_union_right (u v))

public lemma piece (p : D.Nonempty) (u : D ⊆ S) :
    ∃ A, Tested A H ∧ A ⊆ S ∧ ∃ b ∈ D, ∀ᶠ z in 𝓝 b, z ∈ D → z ∈ A := by
  induction s generalizing D with
  | single a => exact ⟨_,a,Subset.rfl,p.choose,p.choose_spec,Eventually.of_forall fun _ ↦ @u _⟩
  | @union A B a _ i j =>
    by_cases e : D ⊆ A
    · obtain ⟨W,v,k,g⟩ := i p e
      exact ⟨W,v,k.trans subset_union_left,g⟩
    · obtain ⟨x,m,w⟩ := not_subset.mp e
      obtain ⟨W,v,k,b,h,r⟩ := j (show (D \ A).Nonempty from ⟨x,m,w⟩)
        (fun _ t ↦ (u t.1).resolve_left t.2)
      refine ⟨W,v,k.trans subset_union_right,b,h.1,?_⟩
      filter_upwards [a.finite.isClosed.isOpen_compl.mem_nhds h.2,r] with z q l f
      exact l ⟨f,q⟩

public theorem full (h : solid H ⊆ H) : solid S ⊆ S := by
  have t := (mono s.sub).trans h
  have k := compact s.finite
  let D := solid S \ S
  have o : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨m,b⟩
    exact inter_mem (mem_interior_iff_mem_nhds.mp (room m s.finite.isClosed b))
      (s.finite.isClosed.isOpen_compl.mem_nhds b)
  have d : closure D ⊆ solid S := closure_minimal sdiff_subset k.isClosed
  have r : frontier D ⊆ frontier (solid S) := by
    intro x m
    have v : x ∈ S := by
      by_contra e
      exact m.2 (interior_maximal (Subset.rfl : D ⊆ D) o ⟨d m.1,e⟩)
    refine ⟨subset_closure (d m.1),?_⟩
    intro y
    obtain ⟨z,q,_,l⟩ := mem_closure_iff_nhds.mp m.1 _
      (mem_interior_iff_mem_nhds.mp (s.thick v (interior_mono t y)))
    exact l q
  by_contra b
  obtain ⟨x,u,v⟩ := not_subset.mp b
  have e : D ≠ univ := by
    obtain ⟨z,m⟩ : S.Nonempty := by
      by_contra! a
      have j := u (fun _ ↦ 1) (differentiable_const _) 0 le_rfl (by simp [a])
      norm_num at j
    exact fun i ↦ (show z ∈ D from i.symm ▸ mem_univ _).2 m
  have w := nonempty_frontier_iff.mpr ⟨(show D.Nonempty from ⟨x,u,v⟩),e⟩
  obtain ⟨A,a,i,z,b,g⟩ := s.piece w (r.trans (rim s.finite.isClosed))
  have p : z ∈ closure (closure D)ᶜ := by
    rw [closure_compl]
    exact fun m ↦ (r b).2 (interior_mono d m)
  obtain ⟨_,m,j⟩ := patch a (k.of_isClosed_subset isClosed_closure d) (d.trans t) b p g
  exact m.2 (i j)

end Family

end
end MandelbrotArea.Periods.Renorm.Envelope
