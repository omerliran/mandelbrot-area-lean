module

public import MandelbrotArea.RimReturnVariable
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
# Simultaneous grazing at the first entries near every marked point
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

/-- Any wide connected set has a point outside the open union of
inverse subdisks arbitrarily close, on the specified scale, to its
marked point near the critical value. -/
public theorem Missing.near_boundary (a : Missing c) (s : InfiniteReturns c)
    (u : r < 1) (k : 0 < C) (b : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S y}, 0 < R → R < δ → IsPreconnected S →
      y ∈ S → dist y c ≤ (C*R)^2 → ¬Narrow S (ε*R^2) →
      ∃ x ∈ S, dist x y ≤ ε*R^2 ∧ ∀ j : Overlap.Lift c R, x ∉ j.g '' ball 0 r := by
  obtain ⟨δ,d,h⟩ := a.variable_diameter s u k b
  refine ⟨δ,d,?_⟩
  intro R S y o t P Y B W
  by_contra! H
  let V := ⋃ j : Overlap.Lift c R, j.g '' ball 0 r
  let D := connectedComponentIn V y
  have G : IsOpen V := isOpen_iUnion fun j ↦ Overlap.inner_open j.branch.source u
  have Z : y ∈ D := mem_connectedComponentIn (mem_iUnion.mpr
    (H _ Y (by rw [dist_self]; positivity)))
  have M : IsPreconnected D := isPreconnected_connectedComponentIn
  have J : D ⊆ V := connectedComponentIn_subset V y
  have N := h o t M (fun _ a ↦ mem_iUnion.mp (J a)) ⟨y,Z,B⟩
  have X : closure D ⊆ closedBall y (ε*R^2) :=
    closure_minimal (fun z l ↦ mem_closedBall.mpr (N _ l _ Z).le) isClosed_closedBall
  have f : closure D ∩ S ⊆ D := by
    intro x e
    have x₀ : x ∈ V := mem_iUnion.mpr (H _ e.2 (mem_closedBall.mp (X e.1)))
    have A : IsPreconnected (insert x D) :=
      M.subset_closure (subset_insert x D) (insert_subset e.1 subset_closure)
    exact A.subset_connectedComponentIn (mem_insert_of_mem x Z) (insert_subset x₀ J)
      (mem_insert x _)
  have l := P.subset_of_closure_inter_subset G.connectedComponentIn ⟨y,Y,Z⟩ f
  exact W (fun _ E _ F ↦ N _ (l E) _ (l F))

@[expose] public def Rims (c x : ℂ) (m : ℕ) (R A : ℝ) :=
  ∀ d ∈ Icc R (256*R), ∃ i < m, d < ‖(quad c)^[i] x‖ ∧
    ‖(quad c)^[i] x‖ < A*d ∧ ∀ j < i, A*d ≤ ‖(quad c)^[j] x‖

public theorem Missing.near_rims (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (k : 0 < C) (b : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S y m}, 0 < R → R < δ → IsPreconnected S →
      MapsTo ((quad c)^[m]) S (closedBall 0 R) →
      y ∈ S → dist y c ≤ (C*R)^2 → ¬Narrow S (ε*R^2) →
      ∃ x ∈ S, dist x y ≤ ε*R^2 ∧ Rims c x m R A := by
  classical
  obtain ⟨δ,r,d,u,h⟩ := a.varying_entry s t
  obtain ⟨η,e,w⟩ := a.near_boundary s u k b
  refine ⟨min δ η,lt_min d e,?_⟩
  intro R S y m o f P M Y B W
  obtain ⟨x,z,D,N⟩ := w o (lt_min_iff.mp f).2 P Y B W
  refine ⟨x,z,D,?_⟩
  intro L l
  have Q := (mem_closedBall_zero_iff.mp (M z)).trans l.1
  have V : ∃ i, ‖(quad c)^[i] x‖ < A*L :=
    ⟨m,Q.trans_lt (lt_mul_of_one_lt_left (o.trans_le l.1) t)⟩
  let i := Nat.find V
  have I : i ≤ m := Nat.find_min' V (Q.trans_lt (lt_mul_of_one_lt_left (o.trans_le l.1) t))
  have Z : ∀ j < i, A*L ≤ ‖(quad c)^[j] x‖ := fun j b ↦ le_of_not_gt (Nat.find_min V b)
  have H : L < ‖(quad c)^[i] x‖ := by
    by_contra! t
    obtain ⟨j,J⟩ := h o (lt_min_iff.mp f).1 l.1 l.2 t Z
    exact N j J
  exact ⟨i,I.lt_of_ne (fun g ↦ by rw [g] at H; exact H.not_ge Q),H,Nat.find_spec V,Z⟩

/-- In the first translate of a small filled set these points are
uniformly dense on the squared scale of the level. -/
public theorem Missing.level_rims (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (b : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n U V R}, Level c (n+1) U V →
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R → R < δ →
      ∀ y ∈ quad c '' filled ((quad c)^[n+1]) U,
        ∃ x ∈ quad c '' filled ((quad c)^[n+1]) U, dist x y ≤ ε*R^2 ∧ Rims c x n R A := by
  obtain ⟨δ,z,h⟩ := a.near_rims s t one_pos (lt_min b one_pos)
  refine ⟨δ,z,?_⟩
  intro n U V R L e f y Y
  let S := filled ((quad c)^[n+1]) U
  have k : critical n c ∈ S := by
    rw [← zero_start]
    exact Level.advance L.critical
  have o := (norm_pos_iff.mpr (s.no_center n)).trans_le (e.2 (mem_image_of_mem _ k))
  have j : MapsTo ((quad c)^[n]) (quad c '' S) (closedBall 0 R) := by
    rintro _ ⟨w,l,rfl⟩
    rw [← iterate_succ_apply]
    exact mem_closedBall_zero_iff.mpr (e.2 (mem_image_of_mem _ (Level.advance l)))
  have v : c ∈ quad c '' S := ⟨0,L.critical,by simp [quad]⟩
  have d : ¬Narrow (quad c '' S) (min ε 1 * R^2) := by
    obtain ⟨w,l,rfl⟩ := e.1
    intro W
    have q := W _ (mem_image_of_mem _ l) _ v
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at q
    exact q.not_ge (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))
  have B : dist y c ≤ (1*R)^2 := by
    obtain ⟨w,l,rfl⟩ := Y
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (e.2 (mem_image_of_mem _ l)) _
  obtain ⟨x,m,p,Q⟩ := h o f
    (L.connected.2.image _ (Envelope.entire c 1).continuous.continuousOn) j Y B d
  exact ⟨x,m,p.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)),Q⟩

public theorem coverage_of_rim_gap (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (t : 1 < A) (b : 0 < ε)
    (g : ∀ δ : ℝ, 0 < δ → ∃ n U V R, Level c (n+1) U V ∧
      IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧ R < δ ∧
      ∃ y ∈ quad c '' filled ((quad c)^[n+1]) U,
        ∀ x ∈ quad c '' filled ((quad c)^[n+1]) U, dist x y ≤ ε*R^2 → ¬Rims c x n R A) :
    Ample c := by
  by_contra K
  have a := (failure_cases s K).resolve_left h
  obtain ⟨δ,z,w⟩ := a.level_rims s t b
  obtain ⟨n,U,V,R,L,d,f,y,Y,Q⟩ := g δ z
  obtain ⟨x,k,p,Z⟩ := w L d f y Y
  exact Q _ k p Z

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
