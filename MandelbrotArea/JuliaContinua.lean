module

public import MandelbrotArea.JuliaIntersection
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Compact connected pieces in a postcritically finite filled set

The retraction gives arbitrarily small connected neighborhoods.
Intersecting with another continuum preserves connectivity.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public structure Piece (c : ℂ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  sub : K ⊆ body c

public lemma cont_point (c : ℂ) (n : ℕ) : Continuous (fun z ↦ point c z n) :=
  (point_continuous n).comp (continuous_const.prodMk continuous_id)

public lemma Piece.single (m : x ∈ body c) : Piece c {x} :=
  ⟨isCompact_singleton,isPreconnected_singleton,singleton_subset_iff.mpr m⟩

public lemma Piece.union (k : Piece c K) (u : Piece c U) (m : (K ∩ U).Nonempty) :
    Piece c (K ∪ U) :=
  ⟨k.compact.union u.compact,k.conn.union m.choose m.choose_spec.1 m.choose_spec.2 u.conn,union_subset k.sub u.sub⟩

public lemma Piece.image (k : Piece c K) (n : ℕ) :
    Piece c ((fun z ↦ point c z n) '' K) :=
  ⟨k.compact.image (cont_point _ _),k.conn.image _ (cont_point _ _).continuousOn,
    image_subset_iff.mpr fun _ v ↦ forward (k.sub v) n⟩

public lemma Piece.inter_of_shrinking (k : Piece c K) (u : Piece c U)
    (h : Shrinking c) (e : interior (body c) = ∅) : Piece c (K ∩ U) :=
  ⟨k.compact.inter_right u.compact.isClosed,
    Shrinking.inter h e k.compact k.conn k.sub u.compact u.conn u.sub,inter_subset_left.trans k.sub⟩

public lemma homeo_conn (k : IsCompact K) (u : Continuous f)
    (l : InjOn f K) (a : IsPreconnected (f '' K)) : IsPreconnected K := by
  apply isPreconnected_closed_iff.mpr
  rintro U V b d m ⟨x,hx,s⟩ ⟨y,hy,t⟩
  obtain ⟨_,_,⟨p,⟨i,j⟩,rfl⟩,q,⟨r,v⟩,g⟩ := isPreconnected_closed_iff.mp a
    _ _ ((k.inter_right b).image u).isClosed ((k.inter_right d).image u).isClosed (by
      rintro _ ⟨z,hz,rfl⟩
      exact (m hz).imp (fun a ↦ ⟨z,⟨hz,a⟩,rfl⟩) fun a ↦ ⟨z,⟨hz,a⟩,rfl⟩)
    ⟨f x,mem_image_of_mem _ hx,x,⟨hx,s⟩,rfl⟩ ⟨f y,mem_image_of_mem _ hy,y,⟨hy,t⟩,rfl⟩
  exact ⟨p,i,j,l r i g ▸ v⟩

public lemma Piece.lift (k : Piece c K) (u : Piece c U)
    (a : Continuous f) (b : InjOn f K) (v : U ⊆ f '' K) :
    Piece c (K ∩ f ⁻¹' U) ∧ f '' (K ∩ f ⁻¹' U) = U := by
  have s := k.compact.inter_right (u.compact.isClosed.preimage a)
  have m : f '' (K ∩ f ⁻¹' U) = U := by
    refine Set.Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro y hy
    obtain ⟨x,t,rfl⟩ := v hy
    exact ⟨x,⟨t,hy⟩,rfl⟩
  exact ⟨⟨s,homeo_conn s a (b.mono inter_subset_left) (m.symm ▸ u.conn),
    inter_subset_left.trans k.sub⟩,m⟩

public lemma Shrinking.neighborhood (h : Shrinking c)
    (o : U ∈ 𝓝 x) (m : x ∈ body c) :
    ∃ K, Piece c K ∧ K ⊆ U ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ body c, dist z x < r → z ∈ K := by
  have a := (Shrinking.retract_cont h).tendsto x
  rw [retract_self m] at a
  obtain ⟨r,p,t⟩ := Metric.mem_nhds_iff.mp (a o)
  let V := closedBall x (r/2)
  refine ⟨retract c '' V,⟨(isCompact_closedBall _ _).image (Shrinking.retract_cont h),
    isPreconnected_closedBall.image _ (Shrinking.retract_cont h).continuousOn,
    image_subset_iff.mpr fun z _ ↦ Shrinking.retract_mem h z⟩,
    image_subset_iff.mpr ((closedBall_subset_ball (half_lt_self p)).trans t),r/2,half_pos p,?_⟩
  exact fun z hz d ↦ ⟨z,mem_closedBall.mpr d.le,retract_self hz⟩

public theorem Shrinking.pieces (h : Shrinking c) (d : 0 < δ) :
    ∃ (T : Finset ↥(body c)) (S : ↥T → Set ℂ),
      (∀ i, Piece c (S i) ∧ S i ⊆ ball i.val.val δ) ∧
      (∀ x ∈ body c, ∃ i, x ∈ S i) := by
  choose K k a r p b using fun y : ↥(body c) ↦
    Shrinking.neighborhood h (ball_mem_nhds _ d) y.property
  obtain ⟨T,m⟩ := (body_compact h.mem).elim_nhds_subcover'
    (fun y v ↦ ball y (r ⟨y,v⟩)) (fun _ _ ↦ ball_mem_nhds _ (p _))
  refine ⟨T,fun i ↦ K i.val,fun i ↦ ⟨k _,a _⟩,fun x hx ↦ ?_⟩
  obtain ⟨i,v⟩ := mem_iUnion.mp (m hx)
  obtain ⟨d,r⟩ := mem_iUnion.mp v
  exact ⟨⟨i,d⟩,b i x hx r⟩

public lemma Piece.inter (k : Piece c K) (u : Piece c U)
    (h : ReturnJet.finiteCritical c) (e : c ∉ centers) : Piece c (K ∩ U) :=
  Piece.inter_of_shrinking k u (finite_shrinking h e) (no_interior h e)

public lemma neighborhood (h : ReturnJet.finiteCritical c) (e : c ∉ centers)
    (o : U ∈ 𝓝 x) (m : x ∈ body c) :
    ∃ K, Piece c K ∧ K ⊆ U ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ body c, dist z x < r → z ∈ K :=
  Shrinking.neighborhood (finite_shrinking h e) o m

public theorem pieces (h : ReturnJet.finiteCritical c) (e : c ∉ centers) (d : 0 < δ) :
    ∃ (T : Finset ↥(body c)) (S : ↥T → Set ℂ),
      (∀ i, Piece c (S i) ∧ S i ⊆ ball i.val.val δ) ∧
      (∀ x ∈ body c, ∃ i, x ∈ S i) :=
  Shrinking.pieces (finite_shrinking h e) d

end
end MandelbrotArea.Periods.Renorm.Julia
