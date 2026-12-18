module

public import MandelbrotArea.RimReturnOverlapInside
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
# Connected inverse disks with arbitrarily many branches at each depth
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

public lemma Overlap.same (a : Chart c R i f g) (b : Chart c R i f G)
    (e : (g '' disk ∩ G '' disk).Nonempty) : EqOn g G disk := by
  obtain ⟨_,mem,⟨v,d,rfl⟩⟩ := e
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq a.source.ana b.source.ana
    (convex_ball _ _).isPreconnected d
  filter_upwards [(b.source.ana _ d).continuousAt.eventually
    (a.source_open.mem_nhds mem),isOpen_ball.mem_nhds d] with z h m
  obtain ⟨w,p,q⟩ := h
  have y := a.target.inj p m (by rw [← a.solves _ p,q,b.solves _ m])
  exact (congrArg g y.symm).trans q

public lemma Overlap.inner_open (a : Sheet g) (b : r < 1) :
    IsOpen (g '' ball 0 r) :=
  (DiskMap.of_bij a.ana ⟨mapsTo_image _ _,a.inj,surjOn_image _ _⟩).openImage
    _ isOpen_ball (ball_subset_ball b.le)

public theorem Missing.finite_cover (a : Missing c) (p : r < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type*} {R U f} {i : ι} {I : Finset ι}
      {g : ι → ℂ → ℂ} {d : ι → ℕ}, 0 < R → R < δ → R ≤ ‖deriv f 0‖ →
      (∀ j ∈ I, Chart c R (d j) f (g j) ∧ ∀ k < d j, R ≤ ‖(quad c)^[k] (g j 0)‖) →
      IsPreconnected U → U ⊆ ⋃ j ∈ I, g j '' closedBall 0 r →
      i ∈ I → (∀ j ∈ I, d i ≤ d j) → (U ∩ g i '' closedBall 0 r).Nonempty →
        U ⊆ g i '' closedBall 0 α := by
  obtain ⟨δ,b,h⟩ := a.inside p q
  refine ⟨δ,b,?_⟩
  intro ι R U f i I g d o t D w u H k l m
  have B (j) (n : j ∈ I) : ContinuousOn (g j) (closedBall 0 r) :=
    (w j n).1.source.ana.continuousOn.mono (closedBall_subset_ball (p.trans q))
  refine Overlap.union (d:=d) (C:=fun j ↦ g j '' closedBall 0 α)
    (fun j n ↦ ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn (B j n)).isClosed)
    (fun j n ↦ (convex_closedBall _ _).isPreconnected.image _ (B j n))
    (fun _ _ ↦ image_mono (closedBall_subset_closedBall p.le)) ?_ u H k l m
  intro j J v V _ e E
  rcases e.eq_or_lt with y|y
  · have x := (w v V).1
    rw [← y] at x
    have z := Overlap.same (w j J).1 x (E.mono (inter_subset_inter
      (image_mono (closedBall_subset_ball (p.trans q)))
      (image_mono (closedBall_subset_ball q))))
    rintro _ ⟨w,k,rfl⟩
    exact ⟨_,k,z (closedBall_subset_ball q k)⟩
  exact h o t y (w _ J).1 D (w _ V).1 (w _ V).2 E

public lemma Overlap.finite_link {ι : Type*} {U : Set ℂ}
    {V : ι → Set ℂ} {P : ι → Prop}
    (t : IsPreconnected U) (X : x ∈ U) (Y : y ∈ U)
    (H : ∀ z ∈ U, ∃ j, P j ∧ z ∈ V j ∧ IsOpen (V j) ∧ IsPreconnected (V j)) :
    ∃ (I : Finset ι) (W : Set ℂ), (∀ j ∈ I, P j) ∧ IsPreconnected W ∧
      x ∈ W ∧ y ∈ W ∧ W ⊆ ⋃ j ∈ I, V j := by
  classical
  refine t.induction₂ (fun z w ↦ ∃ (I : Finset ι) (W : Set ℂ), (∀ j ∈ I, P j) ∧ IsPreconnected W ∧
    z ∈ W ∧ w ∈ W ∧ W ⊆ ⋃ j ∈ I, V j) ?_ ?_ ?_ X Y
  · intro z a
    obtain ⟨j,k,f,u,b⟩ := H z a
    filter_upwards [mem_nhdsWithin_of_mem_nhds (u.mem_nhds f)] with w g
    exact ⟨{j},V j,by simpa using k,b,f,g,by simp⟩
  · rintro u v w _ _ _ ⟨I,B,i,b,M,N,Q⟩ ⟨J,D,j,d,E,F,T⟩
    refine ⟨I ∪ J,B ∪ D,?_,b.union v N E d,Or.inl M,Or.inr F,?_⟩
    · intro l k
      exact (Finset.mem_union.mp k).elim (i _) (j _)
    intro z e
    rcases e with e|e
    · obtain ⟨j,k,h⟩ := mem_iUnion₂.mp (Q e)
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_union_left _ k,h⟩
    obtain ⟨j,k,h⟩ := mem_iUnion₂.mp (T e)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_union_right _ k,h⟩
  rintro _ _ _ _ ⟨I,B,i,b,M,N,Q⟩
  exact ⟨I,B,i,b,N,M,Q⟩

/-- Allow any collection of branches of any depths, all over one
target. A connected set covered by the smaller open images is carried
by a single branch of least depth, on a fixed larger subdisk. -/
public theorem Missing.cover (a : Missing c) (p : r < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type*} {R U f} {i : ι}
      {g : ι → ℂ → ℂ} {d : ι → ℕ}, 0 < R → R < δ → R ≤ ‖deriv f 0‖ →
      (∀ j, Chart c R (d j) f (g j) ∧ ∀ k < d j, R ≤ ‖(quad c)^[k] (g j 0)‖) →
      IsPreconnected U → U ⊆ ⋃ j, g j '' ball 0 r →
      (∀ j, (U ∩ g j '' ball 0 r).Nonempty → d i ≤ d j) →
      (U ∩ g i '' ball 0 r).Nonempty → U ⊆ g i '' closedBall 0 α := by
  classical
  obtain ⟨δ,b,h⟩ := a.finite_cover p q
  refine ⟨δ,b,?_⟩
  rintro ι R U f i g d o t D w u H M ⟨x,l,k⟩ y Y
  obtain ⟨I,W,A,B,C,E,F⟩ := Overlap.finite_link (V:=fun j ↦ g j '' ball 0 r)
    (P:=fun j ↦ d i ≤ d j) u l Y (by
      intro z e
      obtain ⟨j,m⟩ := mem_iUnion.mp (H e)
      exact ⟨j,M _ ⟨z,e,m⟩,m,Overlap.inner_open (w j).1.source (p.trans q),
        (convex_ball _ _).isPreconnected.image _ ((w j).1.source.ana.continuousOn.mono
          (ball_subset_ball (p.trans q).le))⟩)
  refine h (I:=insert i I) o t D (fun j _ ↦ w j) B ?_ (Finset.mem_insert_self _ _)
    ?_ ⟨x,C,image_mono ball_subset_closedBall k⟩ E
  · intro z Z
    obtain ⟨j,m,a⟩ := mem_iUnion₂.mp (F Z)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem m,image_mono ball_subset_closedBall a⟩
  intro j m
  rcases Finset.mem_insert.mp m with rfl|e
  · exact le_rfl
  exact A j e

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
