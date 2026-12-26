module

public import MandelbrotArea.MultiplierCover
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convex patches near the exceptional multiplier

The punctured multiplier disk admits three convex charts. Each reaches
the unit disk arbitrarily close to 1. Every nonempty overlap also
approaches 1, so agreement with a common local chart implies agreement
on the entire overlap.
-/

open Set Function Filter Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Sheets
noncomputable section

variable {R r : ℝ} {S T : Set ℂ} {w z : ℂ} {f g F : ℂ → ℂ}

public structure Patch (R : ℝ) (S : Set ℂ) : Prop where
  op : IsOpen S
  cv : Convex ℝ S
  sub : S ⊆ ball 0 R
  avoids : (1:ℂ) ∉ S
  near : (1:ℂ) ∈ closure (S ∩ ball 0 1)

/-- Every half-plane with 1 on the boundary and an interior point of the
unit disk gives a patch after intersection with the larger disk. -/
public lemma half_patch (p : 1 < R) (L : ℂ →L[ℝ] ℝ)
    (m : z ∈ ball (0:ℂ) 1) (v : L 1 < L z) :
    Patch R (ball 0 R ∩ {w | L 1 < L w}) := by
  refine ⟨isOpen_ball.inter (isOpen_lt continuous_const L.continuous),
    (convex_ball _ _).inter (convex_halfSpace_gt L.isLinear _),
    inter_subset_left,fun h ↦ lt_irrefl (L 1) h.2,?_⟩
  have u : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_one]
  have t : openSegment ℝ z 1 ⊆ ball (0:ℂ) 1 :=
    ((convex_ball _ _).openSegment_interior_closure_subset_interior
      (by rwa [isOpen_ball.interior_eq]) u).trans interior_subset
  apply closure_mono _ (segment_subset_closure_openSegment (right_mem_segment ℝ z 1))
  intro w h
  refine ⟨⟨ball_subset_ball p.le (t h),?_⟩,t h⟩
  obtain ⟨a,b,d,_,e,rfl⟩ := h
  change L 1 < L (a • z + b • (1:ℂ))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left v d,congrArg (fun t ↦ t * L 1) e]

/-- The half-planes are Re w < 1, Re w + Im w > 1 and Re w − Im w > 1. -/
public theorem patch_at {w : ℂ} {R : ℝ} (p : 1 < R) (m : w ∈ ball 0 R) (n : w ≠ 1) :
    ∃ S : Set ℂ, Patch R S ∧ w ∈ S := by
  have pick (L : ℂ →L[ℝ] ℝ) (z : ℂ) (a : z ∈ ball (0:ℂ) 1)
      (b : L 1 < L z) (v : L 1 < L w) : ∃ S : Set ℂ, Patch R S ∧ w ∈ S :=
    ⟨_,half_patch p L a b,m,v⟩
  by_cases l : w.re < 1
  · apply pick (-Complex.reCLM) 0 (mem_ball_self one_pos)
    · norm_num
    simpa using l
  by_cases u : 1 < w.re + w.im
  · apply pick (Complex.reCLM + Complex.imCLM) ⟨3/5,3/5⟩
    · rw [mem_ball_zero_iff,Complex.norm_def,Real.sqrt_lt' one_pos,Complex.normSq_apply]
      norm_num
    · norm_num
    simpa using u
  have d : 1 < w.re - w.im := by
    by_contra! b
    apply n
    apply Complex.ext <;> simp only [Complex.one_re,Complex.one_im] <;> linarith
  apply pick (Complex.reCLM - Complex.imCLM) ⟨3/5,-(3/5)⟩
  · rw [mem_ball_zero_iff,Complex.norm_def,Real.sqrt_lt' one_pos,Complex.normSq_apply]
    norm_num
  · norm_num
  simpa using d

/-- Each patch has an attracting multiplier in every neighborhood of 1. -/
public lemma Patch.inside (s : Patch R S) (p : 0 < r) :
    ∃ w ∈ S ∩ ball 0 1, w ∈ ball 1 r := by
  obtain ⟨w,m,d⟩ := Metric.mem_closure_iff.mp s.near r p
  exact ⟨w,m,mem_ball.mpr (by rwa [dist_comm])⟩

public lemma Patch.toward (s : Patch R S) (m : w ∈ S) :
    openSegment ℝ w 1 ⊆ S :=
  (s.cv.openSegment_interior_closure_subset_interior
    (by rwa [s.op.interior_eq]) (closure_mono inter_subset_left s.near)).trans interior_subset

/-- The common portion of two patches can be outside the unit disk.
If nonempty, it still approaches 1 along a straight segment. -/
public lemma Patch.overlap (s : Patch R S) (t : Patch R T) (m : (S ∩ T).Nonempty) :
    (1:ℂ) ∈ closure (S ∩ T) := by
  obtain ⟨w,a,b⟩ := m
  exact closure_mono (subset_inter (s.toward a) (t.toward b))
    (segment_subset_closure_openSegment (right_mem_segment ℝ w 1))

/-- Agreement near 1 with one common parameter chart extends across overlaps. -/
public theorem patch_unique {S T : Set ℂ} {R r : ℝ} {f g F : ℂ → ℂ}
    (s : Patch R S) (t : Patch R T)
    (an : AnalyticOnNhd ℂ f S) (bn : AnalyticOnNhd ℂ g T)
    (p : 0 < r) (h : EqOn f F (S ∩ ball 1 r)) (k : EqOn g F (T ∩ ball 1 r)) :
    EqOn f g (S ∩ T) := by
  intro w m
  obtain ⟨z,a,d⟩ := Metric.mem_closure_iff.mp (s.overlap t ⟨w,m⟩) r p
  have b : z ∈ ball (1:ℂ) r := mem_ball.mpr (by rwa [dist_comm])
  refine (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (bn.mono inter_subset_right) (s.cv.inter t.cv).isPreconnected a ?_ m
  filter_upwards [(s.op.inter t.op).mem_nhds a,isOpen_ball.mem_nhds b] with y u v
  exact (h ⟨u.1,v⟩).trans (k ⟨u.2,v⟩).symm

/-- A patch and a chart across 1 agree wherever both are defined if
they represent the same parameter on their respective attracting parts. -/
public lemma Patch.agree (s : Patch R S) (an : AnalyticOnNhd ℂ f S)
    (bn : AnalyticOnNhd ℂ g (ball 1 r)) (p : 0 < r)
    (h : EqOn f F (S ∩ ball 0 1)) (k : EqOn g F (ball 1 r ∩ ball 0 1)) :
    EqOn f g (S ∩ ball 1 r) := by
  obtain ⟨w,⟨a,b⟩,d⟩ := s.inside p
  refine (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (bn.mono inter_subset_right) (s.cv.inter (convex_ball 1 r)).isPreconnected
    (show w ∈ S ∩ ball 1 r from ⟨a,d⟩) ?_
  filter_upwards [s.op.mem_nhds a,isOpen_ball.mem_nhds b,isOpen_ball.mem_nhds d]
    with y u v t
  exact (h ⟨u,v⟩).trans (k ⟨t,v⟩).symm

/-- Glue the parameter projections of the patches with the chart across 1.
There is no need to choose consistent markings on the overlaps. -/
public theorem patch_glue (p : 1 < R) (q : 0 < r) (an : AnalyticOnNhd ℂ F (ball 1 r))
    (charts : ∀ S, Patch R S → ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f S ∧ EqOn f F (S ∩ ball 1 r)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧ EqOn G F (ball 1 r) ∧
      ∀ {S : Set ℂ} {f : ℂ → ℂ}, Patch R S → AnalyticOnNhd ℂ f S →
        EqOn f F (S ∩ ball 1 r) → EqOn G f S := by
  have value (z : ℂ) : ∃ w : ℂ, (z ∈ ball 1 r → w = F z) ∧
      ∀ {S : Set ℂ} {f : ℂ → ℂ}, Patch R S → AnalyticOnNhd ℂ f S →
        EqOn f F (S ∩ ball 1 r) → z ∈ S → w = f z := by
    by_cases a : z ∈ ball (1:ℂ) r
    · exact ⟨F z,fun _ ↦ rfl,fun _ _ e m ↦ (e ⟨m,a⟩).symm⟩
    by_cases b : z ∈ ball (0:ℂ) R
    · obtain ⟨S,s,m⟩ := patch_at p b (fun e ↦ a (e.symm ▸ mem_ball_self q))
      obtain ⟨f,u,h⟩ := charts S s
      exact ⟨f z,fun e ↦ (a e).elim,fun t v k d ↦ patch_unique s t u v q h k ⟨m,d⟩⟩
    exact ⟨F z,fun _ ↦ rfl,fun t _ _ m ↦ (b (t.sub m)).elim⟩
  choose G h using value
  have root : EqOn G F (ball 1 r) := fun z a ↦ (h z).1 a
  have onPatch {S : Set ℂ} {f : ℂ → ℂ} (s : Patch R S) (u : AnalyticOnNhd ℂ f S)
      (k : EqOn f F (S ∩ ball 1 r)) : EqOn G f S := fun z m ↦ (h z).2 s u k m
  refine ⟨G,?_,root,onPatch⟩
  intro z b
  by_cases e : z = 1
  · subst z
    exact an.congr isOpen_ball root.symm 1 (mem_ball_self q)
  obtain ⟨S,s,m⟩ := patch_at p b e
  obtain ⟨f,u,k⟩ := charts S s
  exact u.congr s.op (onPatch s u k).symm z m

end
end MandelbrotArea.Periods.Sheets
