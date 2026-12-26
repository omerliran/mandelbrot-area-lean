module

public import MandelbrotArea.SlitFoldBasic
import MandelbrotArea.SimpleSeparate
import MandelbrotArea.RescaleClusterBand
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A disk chart around each compact continuum away from the slits

An excluded ray meeting the bounded hull would cross its frontier,
hence meet the original continuum. The same hull criterion survives
cutting down to a bounded component for the Riemann mapping theorem.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {x : ℂ} {α : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {U K : Set ℂ}

public theorem ray_closed (t : Tendsto (fun s => ‖α s‖) atTop atTop) :
    IsClosed (α '' Ici 0) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨r,p⟩ := eventually_atTop.mp (t.eventually_gt_atTop (‖z‖+1))
  have out : z ∉ α '' Icc 0 r := fun e => hz (image_mono Icc_subset_Ici_self e)
  have near := (isCompact_Icc.image α.continuous).isClosed.isOpen_compl.mem_nhds out
  have small := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one ‖z‖))
  refine mem_of_superset (inter_mem near small) ?_
  rintro _ ⟨ne,h⟩ ⟨s,q,rfl⟩
  exact ne ⟨s,⟨q,le_of_not_gt fun v => (p s v.le).not_ge (mem_ball_zero_iff.mp h).le⟩,rfl⟩

private lemma ray_hull (t : Tendsto (fun s => ‖α s‖) atTop atTop)
    (k : IsCompact K) (d : Disjoint (α '' Ici 0) K) :
    Disjoint (α '' Ici 0) (Envelope.solid K) := by
  obtain ⟨R,b⟩ := (Envelope.bounded k.isBounded).subset_closedBall (0:ℂ)
  obtain ⟨s,q,p⟩ := ((eventually_ge_atTop 0).and (t.eventually_gt_atTop R)).exists
  have out : α s ∉ Envelope.solid K := fun e => p.not_ge (mem_closedBall_zero_iff.mp (b e))
  have c : IsPreconnected (α '' Ici 0) := isPreconnected_Ici.image _ α.continuous.continuousOn
  refine disjoint_left.mpr fun z u v => ?_
  obtain ⟨w,i,f⟩ := Visits.Rescaling.Span.ClusterPath.attach c (mem_image_of_mem _ q)
    out ⟨z,u,v⟩
  exact disjoint_left.mp d i (Envelope.rim k.isClosed f)

private lemma chartRoom_of_hull (o : IsOpen U)
    (full : ∀ K ⊆ U, IsCompact K → Envelope.solid K ⊆ U) : ChartRoom U := by
  intro K s k c
  obtain ⟨r,b⟩ := k.isBounded.subset_ball (0:ℂ)
  obtain ⟨a,i⟩ := c.nonempty
  let W := U ∩ ball (0:ℂ) r
  let V := connectedComponentIn W a
  have v : V ⊆ W := connectedComponentIn_subset _ _
  have u : K ⊆ V := c.isPreconnected.subset_connectedComponentIn i (subset_inter s b)
  have e : Bornology.IsBounded V := isBounded_ball.subset (v.trans inter_subset_right)
  have f : ∀ A ⊆ W, IsCompact A → IsConnected A → Envelope.solid A ⊆ W := by
    intro A m j l
    obtain ⟨y,p,q⟩ := j.exists_isMaxOn l.nonempty continuous_id.norm.continuousOn
    refine subset_inter (full A (m.trans inter_subset_left) j) ?_
    exact fun z hz => mem_ball_zero_iff.mpr
      ((hz id differentiable_id _ (norm_nonneg y) (fun _ hy => q hy)).trans_lt
        (mem_ball_zero_iff.mp (m p).2))
  obtain ⟨g,t,_⟩ := riemann (o.inter isOpen_ball).connectedComponentIn
    isPreconnected_connectedComponentIn e (u i) (component_hull f)
  exact ⟨V,v.trans inter_subset_left,u,g,t⟩

public theorem Slits.room (h : Slits m x β i) :
    ChartRoom (uncut (labels m x) β i m) := by
  have eq : uncut (labels m x) β i m = (⋃ j ∈ Iic m, β (j+i) '' Ici 0)ᶜ := by
    ext z
    constructor
    · rintro ⟨v,w⟩ e
      obtain ⟨j,q,t,p,rfl⟩ := mem_iUnion₂.mp e
      rcases (show 0 ≤ t from p).eq_or_lt with e|e
      · subst t
        exact v (h.marked j q).start
      exact w j q ⟨t,e,rfl⟩
    · intro e
      constructor
      · intro v
        obtain ⟨j,q,rfl⟩ := h.all z v
        exact e (mem_iUnion₂.mpr ⟨j,q,0,le_rfl,rfl⟩)
      rintro j q ⟨t,p,rfl⟩
      exact e (mem_iUnion₂.mpr ⟨j,q,t,(show 0 < t from p).le,rfl⟩)
  rw [eq]
  apply chartRoom_of_hull ((finite_Iic m).isClosed_biUnion
    (fun j q => ray_closed (h.escape j q))).isOpen_compl
  intro K s k z hz e
  obtain ⟨j,q,w⟩ := mem_iUnion₂.mp e
  have d : Disjoint (β (j+i) '' Ici 0) K :=
    disjoint_left.mpr fun _ a b => s b (mem_iUnion₂.mpr ⟨j,q,a⟩)
  exact disjoint_left.mp (ray_hull (h.escape j q) k d) w hz

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
