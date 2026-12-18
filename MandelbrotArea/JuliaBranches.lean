module

public import MandelbrotArea.JuliaOrder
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
# Injective branches between compact connected sets

For a return branch, successively pull its source into itself.
The sets at large depth are small by injectivity, so the
displacement has infimum zero on the original source.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

@[expose] public def Covers (c : ℂ) (U V : Set ℂ) (n : ℕ) :=
  ∃ K, Piece c K ∧ K ⊆ U ∧ InjOn (fun z ↦ point c z n) K ∧
    V ⊆ (fun z ↦ point c z n) '' K

public lemma Covers.refl (k : Piece c K) : Covers c K K 0 :=
  ⟨K,k,Subset.rfl,injOn_id _,fun x m ↦ ⟨x,m,rfl⟩⟩

public lemma Covers.mono (a : Covers c U V n) (m : U ⊆ K) : Covers c K V n := by
  obtain ⟨S,k,t,d,q⟩ := a
  exact ⟨S,k,t.trans m,d,q⟩

public lemma Covers.comp (u : InjOn (fun z ↦ point c z n) U)
    (v : InjOn (fun z ↦ point c z i) V) :
    InjOn (fun z ↦ point c z (i+n)) (U ∩ (fun z ↦ point c z n) ⁻¹' V) := by
  rintro x ⟨a,b⟩ y ⟨k,l⟩ d
  apply u a k
  apply v b l
  simpa only [point,iterate_add_apply] using d

public lemma Covers.trans (a : Covers c U V n) (b : Covers c V K i) :
    Covers c U K (i+n) := by
  obtain ⟨A,t,u,v,l⟩ := a
  obtain ⟨B,s,m,p,q⟩ := b
  obtain ⟨d,f⟩ := t.lift s (cont_point c n) v (m.trans l)
  refine ⟨_,d,inter_subset_left.trans u,Covers.comp v p,?_⟩
  rw [← f,image_image] at q
  simpa only [point,iterate_add_apply] using q

public lemma Covers.iterate (k : Piece c K) (p : K.Nonempty)
    (d : InjOn (fun z ↦ point c z n) K)
    (l : K ⊆ (fun z ↦ point c z n) '' K) (i : ℕ) :
    ∃ S, Piece c S ∧ S ⊆ K ∧ InjOn (fun z ↦ point c z (i*n)) S ∧
      ∃ z ∈ S, point c z n ∈ S := by
  induction i with
  | zero =>
    obtain ⟨x,b⟩ := p
    obtain ⟨z,u,v⟩ := l b
    rw [zero_mul]
    exact ⟨K,k,Subset.rfl,injOn_id _,z,u,by exact (congrArg (· ∈ K) v).mpr b⟩
  | succ i ih =>
    obtain ⟨S,a,u,v,x,b,r⟩ := ih
    obtain ⟨t,_⟩ := k.lift a (cont_point c n) d (u.trans l)
    obtain ⟨z,m,q⟩ := l (u b)
    change point c z n = x at q
    rw [Nat.succ_mul]
    exact ⟨_,t,inter_subset_left,Covers.comp d v,z,⟨m,by exact (congrArg (· ∈ S) q).mpr b⟩,by rw [q]; exact ⟨u b,r⟩⟩

public theorem Covers.periodic (a : Covers c K K n) (m : K.Nonempty)
    (h : Recurrence.Nonrecurrent c) (v : 0 < n) :
    ∃ x ∈ K, point c x n = x := by
  obtain ⟨S,k,t,d,l⟩ := a
  have b : S.Nonempty := (m.mono l).of_image
  by_contra! g
  obtain ⟨r,p,q⟩ := k.compact.exists_forall_le'
    ((cont_point c n).dist continuous_id).continuousOn (a:=0)
      (fun x hx ↦ dist_pos.mpr (g x (t hx)))
  obtain ⟨i,u⟩ := eventually_atTop.mp (h.shrinking.injective_shrinks h.empty p)
  obtain ⟨R,A,B,D,x,r',s⟩ := Covers.iterate k b d (t.trans l) i
  exact (u _ (Nat.le_mul_of_pos_right i v) R A D _ s x r').not_ge (q x (B r'))

end
end MandelbrotArea.Periods.Renorm.Julia
