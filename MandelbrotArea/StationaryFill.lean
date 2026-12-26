module

public import MandelbrotArea.StationaryCircle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.Connected.Clopen

/-!
# From a closed circular track to a disk inverse

Descend the lift from the interval to the circle, fill the circle by the
Cauchy transform and continue equality of the lifts back along the access
path. A critical point on the path is excluded at each coincidence by the
analytic inverse on the disk.
-/

open Set Filter Metric Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {R : ℝ} {J G : ℂ → ℂ} {γ β σ α : ℝ → ℂ}

/-- Identify the two endpoints and descend both closed paths to the circle.
Continuity follows from the compactness of the closed parameter interval. -/
private lemma descend_circle
    (s : ContinuousOn σ (Icc 0 1)) (a : ContinuousOn α (Icc 0 1))
    (l : σ 1 = σ 0) (k : α 1 = α 0)
    (q : BijOn σ (Ico 0 1) (sphere 0 R)) :
    ∃ A : ℂ → ℂ, ContinuousOn A (sphere 0 R) ∧ ∀ t ∈ Icc 0 1, A (σ t) = α t := by
  let A := α ∘ invFunOn σ (Ico 0 1)
  have v (t) (ht : t ∈ Ico 0 1) : A (σ t) = α t :=
    congrArg α (q.injOn.leftInvOn_invFunOn ht)
  have w (t) (ht : t ∈ Icc 0 1) : A (σ t) = α t := by
    rcases ht.2.eq_or_lt with rfl | u
    · rw [l,k]
      exact v 0 (left_mem_Ico.mpr zero_lt_one)
    exact v t ⟨ht.1,u⟩
  refine ⟨A,continuousOn_iff_isClosed.mpr ?_,w⟩
  intro V hV
  have u := a.preimage_isClosed_of_isClosed isClosed_Icc hV
  have e := isCompact_Icc.of_isClosed_subset u inter_subset_left
  refine ⟨_,(e.image_of_continuousOn (s.mono inter_subset_left)).isClosed,?_⟩
  ext z
  constructor
  · rintro ⟨hz,j⟩
    obtain ⟨t,ht,rfl⟩ := q.surjOn j
    rw [mem_preimage,v t ht] at hz
    exact ⟨⟨t,⟨Ico_subset_Icc_self ht,hz⟩,rfl⟩,j⟩
  · rintro ⟨⟨t,⟨ht,y⟩,rfl⟩,j⟩
    exact ⟨show A (σ t) ∈ V from w t ht ▸ y,j⟩

/-- Continuous lifts on a preconnected parameter set agree everywhere once
one agrees at one point with a holomorphic inverse. Only the holomorphic
branch is used to exclude critical points at a coincidence. -/
public theorem track_agree {X : Type*} [TopologicalSpace X] {S : Set X} {f b : X → ℂ}
    {U : Set ℂ} (u : IsOpen U) (d : Differentiable ℂ J)
    (g : AnalyticOnNhd ℂ G U) (l : LeftInvOn J G U)
    (s : IsPreconnected S) (a : ContinuousOn f S) (c : ContinuousOn b S)
    (m : MapsTo f S U) (j : ∀ t ∈ S, J (b t) = f t)
    {x : X} (hx : x ∈ S) (e : G (f x) = b x) :
    EqOn (G ∘ f) b S := by
  have ct : ContinuousOn (G ∘ f) S := g.continuousOn.comp a m
  have localEq (t : X) (ht : t ∈ S) :
      ∀ᶠ y in 𝓝[S] t, G (f t) = b t ↔ G (f y) = b y := by
    by_cases h : G (f t) = b t
    · have ne : deriv J (G (f t)) ≠ 0 := by
        have q := (d (G (f t))).hasDerivAt.comp _ (g _ (m ht)).differentiableAt.hasDerivAt
        have r := q.unique ((hasDerivAt_id _).congr_of_eventuallyEq
          (l.eqOn.eventuallyEq_of_mem (u.mem_nhds (m ht))))
        intro z
        rw [z,zero_mul] at r
        exact zero_ne_one r
      have i := (d.analyticAt (G (f t))).hasStrictDerivAt.eventually_left_inverse ne
      have v : Tendsto b (𝓝[S] t) (𝓝 (G (f t))) := h.symm ▸ c t ht
      filter_upwards [(ct t ht).eventually i, v.eventually i,self_mem_nhdsWithin] with y p q hy
      rw [comp_apply,l (m hy)] at p
      rw [j _ hy] at q
      exact iff_of_true h (p.symm.trans q)
    have n : (G ∘ f - b) t ≠ 0 := sub_ne_zero.mpr h
    filter_upwards [((ct.sub c) t ht).tendsto.eventually_ne n] with y hy
    exact iff_of_false h (sub_ne_zero.mp hy)
  intro y hy
  exact (s.induction₂ (fun t z ↦ G (f t) = b t ↔ G (f z) = b z) localEq
    (fun _ _ _ _ _ _ i j ↦ i.trans j) (fun _ _ _ _ i ↦ i.symm) hx hy).mp e

/-- A regular closed circle lift fills the disk. Its inverse agrees all along
any continuous lifted access path ending at the prescribed point. -/
public theorem fill_track (p : 0 < R) (d : Differentiable ℂ J)
    (g : ContinuousOn γ (Icc 0 1)) (f : ContinuousOn β (Icc 0 1))
    (s : ContinuousOn σ (Icc 0 1)) (a : ContinuousOn α (Icc 0 1))
    (m : MapsTo γ (Ico 0 1) (ball 0 R)) (u : γ 1 = σ 0) (l : σ 1 = σ 0)
    (q : BijOn σ (Ico 0 1) (sphere 0 R)) (v : β 1 = α 0) (k : α 1 = α 0)
    (b : ∀ t ∈ Icc 0 1, J (β t) = γ t) (r : ∀ t ∈ Icc 0 1, J (α t) = σ t)
    (n : ∀ t ∈ Icc 0 1, deriv J (α t) ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧ LeftInvOn J G (ball 0 R) ∧
      EqOn (G ∘ γ) β (Ico 0 1) := by
  obtain ⟨A,hA,h⟩ := descend_circle s a l k q
  have j (w) (hw : w ∈ sphere 0 R) : J (A w) = w := by
    obtain ⟨t,ht,rfl⟩ := q.surjOn hw
    rw [h t (Ico_subset_Icc_self ht),r _ (Ico_subset_Icc_self ht)]
  have c (w) (hw : w ∈ sphere 0 R) : deriv J (A w) ≠ 0 := by
    obtain ⟨t,ht,rfl⟩ := q.surjOn hw
    rw [h t (Ico_subset_Icc_self ht)]
    exact n _ (Ico_subset_Icc_self ht)
  have z := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have y := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have i := d.analyticAt (α 0)
  have ne := n 0 z
  have e := i.analyticAt_localInverse ne
  have left := i.hasStrictDerivAt.eventually_left_inverse ne
  have right := i.hasStrictDerivAt.eventually_right_inverse ne
  have w := left.self_of_nhds
  rw [r 0 z] at e right w
  obtain ⟨G,an,sol,t⟩ := circle_inverse p d hA j c
    (q.mapsTo (left_mem_Ico.mpr zero_lt_one)) e (w.trans (h 0 z).symm) right
  have o := (g 1 y).mono Ico_subset_Icc_self
  have x := (f 1 y).mono Ico_subset_Icc_self
  rw [ContinuousWithinAt,u] at o
  rw [ContinuousWithinAt,v] at x
  have : (𝓝[Ico (0:ℝ) 1] 1).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ico zero_ne_one])
  have same : ∀ᶠ t in 𝓝[Ico (0:ℝ) 1] 1, t ∈ Ico 0 1 ∧ G (γ t) = β t := by
    filter_upwards [self_mem_nhdsWithin,o.eventually (eventually_nhdsWithin_iff.mp t),
      x.eventually left] with t ht j q
    rw [b _ (Ico_subset_Icc_self ht)] at q
    exact ⟨ht,(j (m ht)).trans q⟩
  obtain ⟨t,ht,eq⟩ := same.exists
  exact ⟨G,an,sol,track_agree isOpen_ball d an sol isPreconnected_Ico
    (g.mono Ico_subset_Icc_self) (f.mono Ico_subset_Icc_self) m
    (fun t u ↦ b t (Ico_subset_Icc_self u)) ht eq⟩

end
end MandelbrotArea.Periods.Stationary
