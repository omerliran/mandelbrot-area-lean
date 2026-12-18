module

public import MandelbrotArea.ReturnDivisibility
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
# The postcritical partition has no periodic points

The whole closed critical orbit is in each tower. Intersecting with
the tiles gives a disjoint decomposition into compact sets, and the
dynamical map advances the index by one.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Julia

@[expose] public def orbitSet (c : ℂ) := closure (range (point c 0))

public theorem tower_closed (s : Level c q U V) : orbitSet c ⊆ tower c q U :=
  closure_minimal (by rintro _ ⟨j,rfl⟩; exact ⟨_,Nat.mod_lt _ s.pos,s.visit j⟩)
    (family_tower s).finite.isClosed

public theorem no_periodic (s : InfiniteReturns c) (u : x ∈ orbitSet c)
    (p : 0 < i) : point c x i ≠ x := by
  obtain ⟨N,f⟩ := high_periods s i
  obtain ⟨q,l,U,V,r⟩ := frequently_atTop.mp (infinite_iff.mp s) N
  exact f.self_of_nhds q l _ _ r _ (tower_closed r u) i p le_rfl

public theorem label (s : InfiniteReturns c) (r : Level c q U V) (u : x ∈ orbitSet c) :
    ∃! i, i < q ∧ x ∈ tile c q U i := by
  obtain ⟨i,b,t⟩ := tower_closed r u
  refine ⟨i,⟨b,t⟩,fun j v ↦ ?_⟩
  by_contra h
  exact no_periodic s u r.pos (point_contact r v.1 b h v.2 t)

public lemma label_step (u : x ∈ orbitSet c ∩ tile c q U i) (j : ℕ) :
    point c x j ∈ orbitSet c ∩ tile c q U ((j+i)%q) := by
  refine ⟨?_,pushed u.2 j⟩
  suffices h : MapsTo (fun z ↦ point c z j) (range (point c 0)) (range (point c 0)) from
    h.closure (cont_point c j) u.1
  rintro _ ⟨n,rfl⟩
  exact ⟨j+n,iterate_add_apply _ _ _ _⟩

public lemma orbitSet_compact (s : InfiniteReturns c) : IsCompact (orbitSet c) := by
  obtain ⟨q,U,V,t⟩ := (infinite_iff.mp s).exists
  exact (family_tower t).finite.of_isClosed_subset isClosed_closure (tower_closed t)

public theorem partition (s : InfiniteReturns c) (r : Level c q U V) :
    (∀ i < q, IsCompact (orbitSet c ∩ tile c q U i) ∧
      (orbitSet c ∩ tile c q U i).Nonempty) ∧
    (∀ x ∈ orbitSet c, ∃! i, i < q ∧ x ∈ tile c q U i) ∧
    ∀ i j, MapsTo (fun x ↦ point c x j) (orbitSet c ∩ tile c q U i)
      (orbitSet c ∩ tile c q U ((j+i)%q)) :=
  ⟨fun i h ↦ ⟨(orbitSet_compact s).inter_right (tile_family r h.le).finite.isClosed,
    _,subset_closure ⟨i,rfl⟩,_,r.critical,rfl⟩,fun _ ↦ label s r,fun _ _ _ t ↦ label_step t _⟩

public theorem Family.interior_piece (s : Family H A) (k : IsPreconnected B)
    (d : B ⊆ interior H) (p : (B ∩ A).Nonempty) : B ⊆ A := by
  intro y m
  by_contra t
  obtain ⟨x,b,a⟩ := p
  obtain ⟨_,_,u,v⟩ := k (interior A) Aᶜ isOpen_interior s.finite.isClosed.isOpen_compl
    (fun _ e ↦ or_iff_not_imp_right.mpr fun f ↦ s.thick (not_not.mp f) (d e))
    ⟨x,b,s.thick a (d b)⟩ ⟨y,m,t⟩
  exact v (interior_subset u)

public lemma Family.frontier (s : Family H A) (k : IsPreconnected S)
    (p : (S ∩ A).Nonempty) (t : ¬ S ⊆ A) : (S ∩ frontier H).Nonempty := by
  obtain ⟨x,b,a⟩ := p
  obtain ⟨y,j,u⟩ := not_subset.mp t
  by_contra e
  obtain ⟨_,_,m,f⟩ := k (interior A) Aᶜ isOpen_interior s.finite.isClosed.isOpen_compl
    (fun z l ↦ or_iff_not_imp_right.mpr fun f ↦ s.thick (not_not.mp f)
      (by_contra fun v ↦ e ⟨z,l,subset_closure (s.sub (not_not.mp f)),v⟩))
    ⟨x,b,s.thick a (by_contra fun v ↦ e ⟨x,b,subset_closure (s.sub a),v⟩)⟩ ⟨y,j,u⟩
  exact f (interior_subset m)

end
end MandelbrotArea.Periods.Renorm.Envelope
