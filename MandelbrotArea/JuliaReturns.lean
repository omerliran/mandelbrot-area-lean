module

public import MandelbrotArea.JuliaBranches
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
# A finite family of targets

Every nontrivial continuum contains a branch mapping onto the
arc from zero to some postcritical point. Take the first time it
hits zero, then the first positive time it hits zero again.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma post_mem (h : c ∈ M) (m : x ∈ post c) : x ∈ body c := by
  obtain ⟨i,rfl⟩ := m
  dsimp only
  rw [← zero_start]
  exact forward (origin h) _

public lemma post_ne (e : c ∉ centers) (m : x ∈ post c) : x ≠ 0 := by
  obtain ⟨i,rfl⟩ := m
  exact fun v ↦ e ⟨i,v⟩

public lemma Piece.first (k : Piece c K) (u : K.Nontrivial)
    (h : Recurrence.Nonrecurrent c) :
    ∃ n : ℕ, 0 ∈ (fun z ↦ point c z n) '' K ∧ InjOn (fun z ↦ point c z n) K := by
  classical
  have t := k.critical h u
  exact ⟨Nat.find t,Nat.find_spec t,k.before h fun _ ↦ Nat.find_min t⟩

public lemma Piece.back (k : Piece c K) (u : K.Nontrivial)
    (h : Recurrence.Nonrecurrent c) (a : 0 ∈ K) :
    ∃ n : ℕ, Covers c K (arc c 0 (Periods.critical n c)) (n+1) := by
  obtain ⟨x,m,v⟩ := u.exists_ne 0
  have t : ((fun z ↦ point c z 1) '' K).Nontrivial := by
    refine ⟨_,mem_image_of_mem _ m,_,mem_image_of_mem _ a,?_⟩
    change quad c x ≠ quad c 0
    simpa [quad] using v
  obtain ⟨n,⟨_,⟨y,b,rfl⟩,l⟩,g⟩ := (k.image 1).first t h
  have I := span_piece h (origin h.mem) (k.sub b)
  have L := k.span a b
  have G : InjOn (fun z ↦ point c z (n+1)) (arc c 0 y) := by
    intro z hz w hw i
    apply initial h (k.sub b) hz hw
    apply g (mem_image_of_mem _ (L hz)) (mem_image_of_mem _ (L hw))
    simpa only [point,iterate_succ_apply,iterate_zero_apply] using i
  refine ⟨n,_,I,L,G,(I.image (n+1)).span ⟨y,right _ _ _,?_⟩ ⟨0,left _ _ _,zero_start _ _⟩⟩
  simpa only [point,iterate_succ_apply,iterate_zero_apply] using l

public theorem Piece.branch (k : Piece c K) (u : K.Nontrivial)
    (h : Recurrence.Nonrecurrent c) :
    ∃ x ∈ post c, ∃ n : ℕ, 0 < n ∧ Covers c K (arc c 0 x) n := by
  obtain ⟨j,t,v⟩ := k.first u h
  obtain ⟨n,w⟩ := (k.image j).back (u.image_of_injOn v) h t
  have d : Covers c K ((fun z ↦ point c z j) '' K) j := ⟨K,k,Subset.rfl,v,Subset.rfl⟩
  exact ⟨_,⟨n,rfl⟩,n+1+j,by omega,d.trans w⟩

public lemma Piece.except_one (k : Piece c K) (u : K.Nontrivial)
    (h : Recurrence.Nonrecurrent c) (z : ℂ) :
    ∃ V, Piece c V ∧ V.Nontrivial ∧ V ⊆ K ∧ z ∉ V := by
  obtain ⟨x,a,d⟩ := u.exists_ne z
  obtain ⟨y,b,l⟩ := u.exists_ne x
  obtain ⟨S,s,o,r,p,f⟩ := h.shrinking.neighborhood (isClosed_singleton.isOpen_compl.mem_nhds d) (k.sub a)
  let t := min r (dist y x) / 2
  have A : 0 < t := half_pos (lt_min p (dist_pos.mpr l))
  have R : t < min r (dist y x) := half_lt_self (lt_min p (dist_pos.mpr l))
  obtain ⟨w,i,v⟩ := k.conn.intermediate_value a b (continuous_id.dist continuous_const).continuousOn
    (show t ∈ Icc (dist x x) (dist y x) by rw [dist_self]; exact ⟨A.le,(lt_min_iff.mp R).2.le⟩)
  change dist w x = t at v
  exact ⟨_,k.inter_of_shrinking s h.shrinking h.empty,⟨w,⟨i,f w (k.sub i) (v.trans_lt (lt_min_iff.mp R).1)⟩,
    x,⟨a,f x (k.sub a) (by rwa [dist_self])⟩,dist_pos.mp (A.trans_eq v.symm)⟩,
    inter_subset_left,fun g ↦ o g.2 rfl⟩

public lemma Piece.except (k : Piece c K) (u : K.Nontrivial)
    (h : Recurrence.Nonrecurrent c) (l : P.Finite) :
    ∃ V, Piece c V ∧ V.Nontrivial ∧ V ⊆ K ∧ Disjoint V P := by
  induction P, l using Set.Finite.induction_on with
  | empty => exact ⟨K,k,u,Subset.rfl,disjoint_empty _⟩
  | @insert z T _ _ ih =>
    obtain ⟨S,s,v,m,d⟩ := ih
    obtain ⟨V,a,t,l,r⟩ := s.except_one v h z
    refine ⟨_,a,t,l.trans m,disjoint_left.mpr ?_⟩
    rintro _ i (rfl|f)
    · exact r i
    · exact disjoint_left.mp d (l i) f

end
end MandelbrotArea.Periods.Renorm.Julia
