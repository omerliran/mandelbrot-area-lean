module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryLiftClearRadial
import MandelbrotArea.SolidDisk
import MandelbrotArea.TargetChart

/-!
# Pushing a compact set off a compact subset of a marked disk

The deformation is fixed outside a compact subdisk. No boundary values
of the chart are needed.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

/-- Transfer a deformation supported in a concentric subdisk to the plane. -/
private lemma extend_clear {χ : ℂ → ℂ} (h : DiskMap χ D) (q : r < 1)
    {F : I × ℂ → ℂ} (c : Continuous F)
    (m : ∀ t, ∀ z ∈ disk, F (t,z) ∈ disk)
    (v : ∀ t, ∀ z, r ≤ ‖z‖ → F (t,z) = z) :
    ∃ H : I × ℂ → ℂ, Continuous H ∧
      (∀ t, ∀ z ∈ disk, H (t,χ z) = χ (F (t,z))) ∧ ∀ t, ∀ z ∉ D, H (t,z) = z := by
  let g (w : I × ℂ) := (w.1,invFunOn χ disk w.2)
  let H (w : I × ℂ) := if w.2 ∈ D then χ (F (g w)) else w.2
  have eq (t : I) (z : ℂ) (a : z ∈ disk) : H (t,χ z) = χ (F (t,z)) := by
    simp only [H,g,ite_eq_left (h.bij.mapsTo a),h.bij.invOn_invFunOn.1 a]
  have out (t : I) (z : ℂ) (a : z ∉ D) : H (t,z) = z := ite_eq_right a
  refine ⟨H,continuous_iff_continuousAt.mpr ?_,eq,out⟩
  have op : IsOpen D := by
    rw [← h.bij.image_eq]
    exact h.openImage _ isOpen_ball Subset.rfl
  let S := χ '' closedBall 0 r
  have sub : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball q
  have cp : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn
    (h.analytic.continuousOn.mono sub)
  intro w
  have proj : ContinuousAt Prod.snd w := continuousAt_snd
  by_cases y : w.2 ∈ D
  · have a : ContinuousAt g w := continuousAt_fst.prodMk
      ((h.inverse _ y).continuousAt.comp proj)
    have e : F (g w) ∈ disk := m _ _ (invFunOn_pos (h.bij.surjOn y)).1
    have fg : ContinuousAt (F ∘ g) w := c.continuousAt.comp a
    refine ((h.analytic _ e).continuousAt.comp (f := F ∘ g) fg).congr ?_
    filter_upwards [proj.eventually (op.eventually_mem y)] with u hu
    exact (show H u = χ (F (g u)) from ite_eq_left hu).symm
  have n : w.2 ∉ S := fun z ↦ y (h.bij.mapsTo.image_subset (image_mono sub z))
  refine proj.congr ?_
  filter_upwards [proj.eventually (cp.isClosed.isOpen_compl.eventually_mem n)] with u hu
  rcases u with ⟨t,z⟩
  change z ∉ S at hu
  by_cases x : z ∈ D
  · obtain ⟨a,ha,rfl⟩ := h.bij.surjOn x
    have k : r ≤ ‖a‖ := le_of_not_gt fun l ↦ hu ⟨a,mem_closedBall_zero_iff.mpr l.le,rfl⟩
    exact ((eq t a ha).trans (congrArg χ (v t a k))).symm
  exact (out t z x).symm

/-- Clear a compact obstacle by moving the compact set avoiding the mark.
The center remains fixed and has no other preimages throughout the homotopy. -/
public theorem clear_disk {χ : ℂ → ℂ} {D K L : Set ℂ} (h : DiskMap χ D) (k : IsCompact K)
    (u : K ⊆ D) (l : IsCompact L) (e : χ 0 ∉ L) :
    ∃ F : I × ℂ → ℂ, Continuous F ∧ (∀ z, F (0,z) = z) ∧
      (∀ z ∈ L, F (1,z) ∉ K) ∧ ∀ t, (∀ z ∈ D, F (t,z) ∈ D) ∧
        F (t,χ 0) = χ 0 ∧ (∀ z ∈ D, F (t,z) = χ 0 → z = χ 0) ∧ ∀ z ∉ D, F (t,z) = z := by
  obtain ⟨r,p,q,sub⟩ := Envelope.circle h k u
  have miss : χ ⁻¹' Lᶜ ∈ 𝓝 (0:ℂ) := (h.analytic _ Charts.center_mem).continuousAt.preimage_mem_nhds
    (l.isClosed.isOpen_compl.mem_nhds e)
  obtain ⟨δ,d,a⟩ := Metric.mem_nhds_iff.mp miss
  obtain ⟨F,c,v,b,m⟩ := clear_unit p q d
  obtain ⟨H,j,w,f⟩ := extend_clear h q c (fun t ↦ (m t).1) (fun t ↦ (m t).2.2.2)
  have center (t : I) : H (t,χ 0) = χ 0 := by rw [w t 0 Charts.center_mem,(m t).2.1]
  refine ⟨H,j,?_,?_,fun t ↦ ⟨?_,center t,?_,f t⟩⟩
  · intro z
    by_cases y : z ∈ D
    · obtain ⟨g,gp,rfl⟩ := h.bij.surjOn y
      rw [w _ _ gp,v]
    exact f 0 z y
  · intro z hz yin
    by_cases y : z ∈ D
    · obtain ⟨g,gp,rfl⟩ := h.bij.surjOn y
      have high : δ ≤ ‖g‖ := le_of_not_gt (fun hlow ↦ (a (mem_ball_zero_iff.mpr hlow)) hz)
      rw [w _ _ gp] at yin
      obtain ⟨z,pz,eqz⟩ := sub yin
      have meq := h.bij.injOn (ball_subset_ball q.le pz) ((m 1).1 g gp) eqz
      exact (b g high).not_gt (meq ▸ mem_ball_zero_iff.mp pz)
    rw [f 1 z y] at yin
    exact y (u yin)
  · intro z hz
    obtain ⟨g,gp,rfl⟩ := h.bij.surjOn hz
    rw [w _ _ gp]
    exact h.bij.mapsTo ((m t).1 _ gp)
  intro z hz eql
  obtain ⟨g,gp,rfl⟩ := h.bij.surjOn hz
  rw [w _ _ gp] at eql
  exact congrArg χ ((m t).2.2.1 g (h.bij.injOn ((m t).1 _ gp) Charts.center_mem eql))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
