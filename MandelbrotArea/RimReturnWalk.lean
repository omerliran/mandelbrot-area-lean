module

public import MandelbrotArea.RimReturnPatch
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Passing from a connected set to a finite sequence of disks
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

/-- A disk in an open set, without a specific choice of center. -/
public structure Piece (U V : Set ℂ) : Prop where
  ball : ∃ x r, V = Metric.ball x r
  subset : V ⊆ U

public lemma Piece.convex (a : Piece U V) : Convex ℝ V := by
  obtain ⟨x,r,e⟩ := a.ball
  rw [e]
  exact convex_ball _ _

public lemma Piece.patch (a : Piece U V) : Patch V := by
  obtain ⟨x,r,e⟩ := a.ball
  rw [e]
  exact disk_patch x r

public inductive Walk (U : Set ℂ) : ℕ → Set ℂ → Prop
  | start {V : Set ℂ} (a : Piece U V) (h : 0 ∈ V) : Walk U 0 V
  | next {V W : Set ℂ} {n : ℕ} (h : Walk U n V) (a : Piece U W)
      (k : (V ∩ W).Nonempty) : Walk U (n+1) W

public lemma Walk.endpiece (w : Walk U n V) : Piece U V := by
  cases w with
  | start a _ => exact a
  | next _ a _ => exact a

@[expose] public def reachable (U : Set ℂ) := {x | ∃ n V, Walk U n V ∧ x ∈ V}

public lemma starts (p : IsOpen U) (m : (0:ℂ) ∈ U) : 0 ∈ reachable U := by
  obtain ⟨r,b,h⟩ := Metric.isOpen_iff.mp p _ m
  exact ⟨0,_,Walk.start ⟨⟨_,_,rfl⟩,h⟩ (mem_ball_self b),mem_ball_self b⟩

public lemma open_reach (U : Set ℂ) : IsOpen (reachable U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨n,V,w,m⟩
  exact mem_of_superset (w.endpiece.patch.isOpen.mem_nhds m) (fun z k ↦ ⟨_,_,w,k⟩)

public lemma open_rest (p : IsOpen U) : IsOpen (U \ reachable U) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨m,t⟩
  obtain ⟨r,b,h⟩ := Metric.isOpen_iff.mp p _ m
  refine ⟨r,b,fun z d ↦ ⟨h d,?_⟩⟩
  rintro ⟨n,V,w,v⟩
  exact t ⟨_,_,w.next ⟨⟨_,_,rfl⟩,h⟩ ⟨_,v,d⟩,mem_ball_self b⟩

public theorem reach (p : IsOpen U) (b : IsPreconnected V) (h : V ⊆ U)
    (m : 0 ∈ V) : V ⊆ reachable U := by
  apply b.subset_left_of_subset_union (open_reach _) (open_rest p)
    disjoint_sdiff_right _ ⟨0,m,starts p (h m)⟩
  exact fun x d ↦ by
    by_cases l : x ∈ reachable U
    · exact Or.inl l
    exact Or.inr ⟨h d,l⟩

public theorem Walk.patch (w : Walk U n V) (k : ∀ m, Walk U m V → n ≤ m) :
    ∃ P, Patch P ∧ IsPreconnected P ∧ P ⊆ U ∧ 0 ∈ P ∧ V ⊆ P ∧
      ∀ z ∈ P, z ∉ V → ∃ m < n, ∃ Q, Walk U m Q ∧ z ∈ Q := by
  induction w with
  | start a b => exact ⟨_,a.patch,a.convex.isPreconnected,a.subset,b,subset_rfl,fun _ p q ↦ (q p).elim⟩
  | @next V W n w a h ih =>
    obtain ⟨P,d,c₀,p,m,t,f⟩ := ih (fun i v ↦ Nat.le_of_succ_le_succ (k _ (v.next a h)))
    have q : P ∩ W = V ∩ W := by
      refine Subset.antisymm (fun x z ↦ ⟨?_,z.2⟩) (inter_subset_inter_left _ t)
      by_contra l
      obtain ⟨i,v,Q,b,u⟩ := f x z.1 l
      exact v.not_ge (Nat.le_of_succ_le_succ (k _ (b.next a ⟨_,u,z.2⟩)))
    have o : IsPreconnected (P ∩ W) := q.symm ▸ (w.endpiece.convex.inter a.convex).isPreconnected
    refine ⟨_,d.merge a.patch o (q.symm ▸ h),c₀.union' (q.symm ▸ h) a.convex.isPreconnected,
      union_subset p a.subset,
      Or.inl m,subset_union_right,?_⟩
    intro z r e
    by_cases y : z ∈ V
    · exact ⟨n,Nat.lt_succ_self _,V,w,y⟩
    obtain ⟨i,v,T,b,u⟩ := f z (r.resolve_right e) y
    exact ⟨i,Nat.lt_succ_of_lt v,T,b,u⟩

public theorem route (a : z ∈ reachable U) :
    ∃ P, Patch P ∧ IsPreconnected P ∧ P ⊆ U ∧ 0 ∈ P ∧ z ∈ P := by
  classical
  obtain ⟨n,V,w,m⟩ := a
  have h : ∃ n, Walk U n V := ⟨_,w⟩
  obtain ⟨P,p,c₀,d,e,k,_⟩ := Walk.patch (Nat.find_spec h) (fun _ q ↦ Nat.find_min' h q)
  exact ⟨_,p,c₀,d,e,k m⟩

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
