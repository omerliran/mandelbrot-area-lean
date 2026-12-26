module

public import MandelbrotArea.SingleCutBasic
import MandelbrotArea.SimpleDomainRoot
import MandelbrotArea.RescaleClusterBand
import MandelbrotArea.RayStripSign

/-!
# Separation by a single ray

The projected path has compact hull disjoint from the starting point of
the ray. A continuous square root on the hull determines a single sign
along the original path.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {K : Set ℂ} {x a c : ℂ} {α : C(ℝ,ℂ)} {P : ℂ ≃ₜ ℂ}

private lemma start_outside_hull (t : Tendsto (fun s => ‖α s‖) atTop atTop)
    (k : IsCompact K) (d : Disjoint (α '' Ici 0) K) : α 0 ∉ Envelope.solid K := by
  obtain ⟨R,b⟩ := (Envelope.bounded k.isBounded).subset_closedBall (0:ℂ)
  obtain ⟨s,q,p⟩ := ((eventually_ge_atTop 0).and (t.eventually_gt_atTop R)).exists
  have out : α s ∉ Envelope.solid K := fun e => p.not_ge (mem_closedBall_zero_iff.mp (b e))
  have h : IsPreconnected (α '' Ici 0) := isPreconnected_Ici.image _ α.continuous.continuousOn
  intro i
  obtain ⟨w,u,v⟩ := Visits.Rescaling.Span.ClusterPath.attach h (mem_image_of_mem _ q)
    out ⟨α 0,mem_image_of_mem _ le_rfl,i⟩
  exact disjoint_left.mp d u (Envelope.rim k.isClosed v)

/-- The pushed quadratic map is injective on each path component
over the complement of a ray from its critical value to infinity. -/
public theorem joined_on_cut (t : Tendsto (fun s => ‖α s‖) atTop atTop)
    (p : α 0 = P x) (d : JoinedIn {z | (P ∘ quad x) z ∉ α '' Ici 0} a c)
    (e : (P ∘ quad x) a = (P ∘ quad x) c) : a = c := by
  obtain ⟨γ,h⟩ := d
  let F := P ∘ quad x
  let K := F '' range γ
  have cf : Continuous F := P.continuous.comp (by unfold quad; fun_prop)
  have k : IsCompact K := (isCompact_range γ.continuous).image cf
  have miss : Disjoint (α '' Ici 0) K := by
    apply disjoint_left.mpr
    rintro _ i ⟨_,⟨s,rfl⟩,rfl⟩
    exact h s i
  have ne (z) (i : z ∈ Envelope.solid K) : P.symm z - x ≠ 0 := by
    intro r
    apply start_outside_hull t k miss
    rwa [p,← sub_eq_zero.mp r,P.apply_symm_apply]
  have full : Envelope.solid (Envelope.solid K) ⊆ Envelope.solid K :=
    fun _ i g a R r b => i g a R r (fun _ l => l g a R r b)
  obtain ⟨g,b,q⟩ := solid_root (f := fun z => P.symm z - x) (Envelope.compact k) full
    (P.symm.continuous.sub continuous_const).continuousOn ne
  have m : MapsTo F (range γ) (Envelope.solid K) :=
    fun _ i => Envelope.subset K (mem_image_of_mem _ i)
  have sq (z) (i : z ∈ range γ) : g (F z) ^ 2 = z ^ 2 := by
    rw [q _ (m i)]
    simp [F,quad]
  have u (z) (i : z ∈ range γ) : g (F z) ≠ 0 := by
    intro v
    apply ne _ (m i)
    rw [← q _ (m i),v,zero_pow (by decide : 2 ≠ 0)]
  have eq (z) (i : z ∈ range γ) : (P ∘ quad x) (id z) = (P ∘ quad x) ((g ∘ F) z) := by
    simp only [comp_apply,id_eq,quad,sq z i]
  rcases pushed_sign (isPreconnected_range γ.continuous) continuousOn_id
      (b.comp cf.continuousOn m) eq u with r|r
  · exact (r γ.source_mem_range).trans ((congrArg g e).trans (r γ.target_mem_range).symm)
  exact (r γ.source_mem_range).trans
    ((congrArg (fun z => -g z) e).trans (r γ.target_mem_range).symm)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
