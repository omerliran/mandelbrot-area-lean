module

public import MandelbrotArea.JuliaFolding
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
# The least continuum joining two points

The joining set is defined by intersection. Finite intersection
closure and compactness prove its connectivity with no appeal
to a parametrization by an interval.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

@[expose] public def arc (c x y : ℂ) := {z | ∀ K, Piece c K → x ∈ K → y ∈ K → z ∈ K}

public lemma left (c x y : ℂ) : x ∈ arc c x y := fun _ _ l _ ↦ l

public lemma right (c x y : ℂ) : y ∈ arc c x y := fun _ _ _ r ↦ r

public lemma arc_rev (c x y : ℂ) : arc c x y = arc c y x :=
  Set.ext fun _ ↦ ⟨fun t A k r l ↦ t A k l r,fun t A k r l ↦ t A k l r⟩

public lemma Piece.span (k : Piece c K) (a : x ∈ K) (b : y ∈ K) : arc c x y ⊆ K :=
  fun _ m ↦ m _ k a b

public lemma arc_closed (c x y : ℂ) : IsClosed (arc c x y) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro z m
  change ¬ ∀ K, Piece c K → x ∈ K → y ∈ K → z ∈ K at m
  push Not at m
  obtain ⟨K,k,u,v,t⟩ := m
  exact mem_of_superset (k.compact.isClosed.isOpen_compl.mem_nhds t) (compl_subset_compl.mpr
    (k.span u v))

variable (h : Recurrence.Nonrecurrent c)
include h

public lemma whole : Piece c (body c) :=
  ⟨body_compact h.mem,(h.shrinking.connected_body).isConnected.isPreconnected,Subset.rfl⟩

public lemma thicken (a : x ∈ body c) (b : y ∈ body c)
    (o : IsOpen U) (m : arc c x y ⊆ U) :
    ∃ K, Piece c K ∧ x ∈ K ∧ y ∈ K ∧ K ⊆ U := by
  have L : ∃ K, Piece c K ∧ x ∈ K ∧ y ∈ K ∧ Disjoint K (body c \ U) := by
    apply ((body_compact h.mem).diff o).induction_on
      (p:=fun V ↦ ∃ K, Piece c K ∧ x ∈ K ∧ y ∈ K ∧ Disjoint K V)
    · exact ⟨_,whole h,a,b,disjoint_empty _⟩
    · rintro _ _ t ⟨K,k,i,j,l⟩
      exact ⟨K,k,i,j,l.mono_right t⟩
    · rintro _ _ ⟨K,k,i,j,l⟩ ⟨V,v,r,t,g⟩
      exact ⟨_,k.inter_of_shrinking v h.shrinking h.empty,⟨i,r⟩,⟨j,t⟩,disjoint_union_right.mpr
        ⟨l.mono_left inter_subset_left,g.mono_left inter_subset_right⟩⟩
    · intro z hz
      have t : ¬ ∀ K, Piece c K → x ∈ K → y ∈ K → z ∈ K := fun f ↦ hz.2 (m f)
      push Not at t
      obtain ⟨K,k,i,j,l⟩ := t
      exact ⟨Kᶜ,mem_nhdsWithin_of_mem_nhds (k.compact.isClosed.isOpen_compl.mem_nhds l),
        K,k,i,j,disjoint_compl_right⟩
  obtain ⟨K,k,i,j,d⟩ := L
  exact ⟨K,k,i,j,fun z hz ↦ Classical.byContradiction fun l ↦ disjoint_left.mp d hz ⟨k.sub hz,l⟩⟩

public theorem span_piece (a : x ∈ body c) (b : y ∈ body c) : Piece c (arc c x y) := by
  have t := (whole h).span a b
  have d := arc_closed c x y
  refine ⟨(body_compact h.mem).of_isClosed_subset d t,?_,t⟩
  apply isPreconnected_closed_iff.mpr
  rintro A B i j l ⟨w,f,p⟩ ⟨z,g,q⟩
  by_contra v
  have D : Disjoint (arc c x y ∩ A) (arc c x y ∩ B) :=
    disjoint_left.mpr fun u s m ↦ v ⟨u,s.1,s.2,m.2⟩
  obtain ⟨U,V,o,r,I,J,m⟩ := normal_separation (d.inter i) (d.inter j) D
  obtain ⟨K,k,H,T,s⟩ := thicken h a b (o.union r)
    (fun _ h ↦ (l h).imp (fun a ↦ I ⟨h,a⟩) fun b ↦ J ⟨h,b⟩)
  obtain ⟨u,_,L,R⟩ := k.conn U V o r s
    ⟨w,k.span H T f,I ⟨f,p⟩⟩ ⟨z,k.span H T g,J ⟨g,q⟩⟩
  exact disjoint_left.mp m L R

public lemma triangle (a : x ∈ body c) (b : y ∈ body c) (d : z ∈ body c) :
    arc c x z ⊆ arc c x y ∪ arc c y z :=
  ((span_piece h a b).union (span_piece h b d) ⟨y,right _ _ _,left _ _ _⟩).span
    (Or.inl (left _ _ _)) (Or.inr (right _ _ _))

end
end MandelbrotArea.Periods.Renorm.Julia
