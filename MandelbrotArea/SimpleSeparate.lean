module

public import MandelbrotArea.SimpleDomain
public import MandelbrotArea.HullTests
public import MandelbrotArea.RescaleClusterCut
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Bounded disk neighborhoods separating a compact continuum

For a continuum equal to its hull we use strict entire-function tests to
exclude a disjoint compact set. The component through the given marking
still contains all compact connected hulls and admits a centered chart.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {K C U : Set ℂ} {a : ℂ} {φ : ℂ → ℂ}

/-- The hull of a compact continuum is connected. -/
public theorem solid_connected (k : IsCompact K) (s : IsConnected K) :
    IsConnected (Envelope.solid K) := by
  refine ⟨s.nonempty.mono (Envelope.subset K),?_⟩
  have d := Visits.Rescaling.Span.ClusterPath.trim (V:=Envelope.solid K)
    isPreconnected_univ (Envelope.closed _) s.isPreconnected
    (fun _ h ↦ ⟨mem_univ _,Envelope.subset K h⟩) (fun _ h ↦ Envelope.rim k.isClosed h.2)
  simpa only [univ_inter] using d

/-- The hull condition for Riemann mapping passes to components. -/
public theorem component_hull
    (h : ∀ F ⊆ U, IsCompact F → IsConnected F → Envelope.solid F ⊆ U) :
    ∀ F ⊆ connectedComponentIn U a, IsCompact F → IsConnected F →
      Envelope.solid F ⊆ connectedComponentIn U a := by
  intro F s k c
  obtain ⟨x,i⟩ := c.nonempty
  have v := h F (s.trans (connectedComponentIn_subset _ _)) k c
  rw [connectedComponentIn_eq (s i)]
  exact (solid_connected k c).isPreconnected.subset_connectedComponentIn (Envelope.subset F i) v

/-- A chart disk meets the hull hypothesis of the centered mapping theorem. -/
public theorem disk_hull (d : DiskMap φ U) :
    ∀ F ⊆ U, IsCompact F → IsConnected F → Envelope.solid F ⊆ U :=
  fun _ i k c ↦ Envelope.small_disk d k c.nonempty i

private lemma norm_cut_hull {f : ℂ → ℂ} {M : ℝ} (d : Differentiable ℂ f)
    (F : Set ℂ) (s : F ⊆ {z | ‖f z‖ < M}) (k : IsCompact F) (c : IsConnected F) :
    Envelope.solid F ⊆ {z | ‖f z‖ < M} := by
  obtain ⟨x,i,l⟩ := k.exists_isMaxOn c.nonempty d.continuous.norm.continuousOn
  exact fun _ v ↦ (v f d _ (norm_nonneg (f x)) (fun _ j ↦ l j)).trans_lt (s i)

/-- Finitely many strict tests suffice to exclude the compact obstacle. -/
private lemma separate_open (h : Envelope.solid K ⊆ K) (t : IsCompact C)
    (j : Disjoint K C) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ Disjoint U C ∧
      ∀ F ⊆ U, IsCompact F → IsConnected F → Envelope.solid F ⊆ U := by
  apply t.induction_on (p:=fun A ↦ ∃ U, IsOpen U ∧ K ⊆ U ∧ Disjoint U A ∧
    ∀ F ⊆ U, IsCompact F → IsConnected F → Envelope.solid F ⊆ U)
  · exact ⟨univ,isOpen_univ,subset_univ _,disjoint_empty _,fun _ _ _ _ ↦ subset_univ _⟩
  · rintro A B p ⟨V,o,i,l,g⟩
    exact ⟨V,o,i,l.mono_right p,g⟩
  · rintro A B ⟨V,o,i,l,g⟩ ⟨W,w,m,n,f⟩
    refine ⟨V ∩ W,o.inter w,subset_inter i m,?_,fun F s k c ↦ ?_⟩
    · exact disjoint_union_right.mpr ⟨l.mono_left inter_subset_left,n.mono_left inter_subset_right⟩
    exact subset_inter (g F (s.trans inter_subset_left) k c) (f F (s.trans inter_subset_right) k c)
  intro x i
  have a : x ∉ Envelope.solid K := fun e ↦ disjoint_left.mp j (h e) i
  obtain ⟨f,d,b,y⟩ := Envelope.witness a
  refine ⟨{z | 2 < ‖f z‖},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const d.continuous.norm).mem_nhds y),
    {z | ‖f z‖ < 2},isOpen_lt d.continuous.norm continuous_const,?_,?_,norm_cut_hull d⟩
  · exact fun z e ↦ (b z e).trans_lt one_lt_two
  exact disjoint_left.mpr fun z u v ↦ (show ‖f z‖ < 2 from u).not_ge
    (show 2 < ‖f z‖ from v).le

/-- A bounded disk containing the whole compact continuum and avoiding
the compact obstacle, with the chart centered at a prescribed mark. -/
public theorem separate_disk (k : IsCompact K) (s : IsConnected K)
    (h : Envelope.solid K ⊆ K) (t : IsCompact C) (j : Disjoint K C) (i : a ∈ K) :
    ∃ (Z : Set ℂ) (ψ : ℂ → ℂ), K ⊆ Z ∧ Disjoint Z C ∧ Bornology.IsBounded Z ∧
      DiskMap ψ Z ∧ ψ 0 = a := by
  obtain ⟨V,o,v,l,e⟩ := separate_open h t j
  obtain ⟨r,b⟩ := k.isBounded.subset_ball (0:ℂ)
  let U := V ∩ ball (0:ℂ) r
  let Z := connectedComponentIn U a
  have p : Z ⊆ U := connectedComponentIn_subset _ _
  have u : K ⊆ Z := s.isPreconnected.subset_connectedComponentIn i (subset_inter v b)
  have z : Bornology.IsBounded Z := isBounded_ball.subset (p.trans inter_subset_right)
  have m : ∀ F ⊆ U, IsCompact F → IsConnected F → Envelope.solid F ⊆ U := by
    intro F f g c
    refine subset_inter (e F (f.trans inter_subset_left) g c) ?_
    have n : F ⊆ {x | ‖id x‖ < r} := fun _ y ↦ mem_ball_zero_iff.mp (f y).2
    exact fun _ y ↦ mem_ball_zero_iff.mpr (norm_cut_hull differentiable_id F n g c y)
  obtain ⟨ψ,d,y⟩ := riemann (o.inter isOpen_ball).connectedComponentIn
    isPreconnected_connectedComponentIn z (u i) (component_hull m)
  exact ⟨Z,ψ,u,l.mono_left (p.trans inter_subset_left),z,d,y⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
