import Round
import MandelbrotArea.MarkedPlaneModel

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Parapuzzle.Gluing
open Renorm Corridor Seam Normalize
open Quasiconformal.DouadyHubbard Quasiconformal.SmoothBeltrami
open Quasiconformal.SmoothAnnulusDiffeo
open Quasiconformal.Beltrami Quasiconformal.Cauchy Quasiconformal.BeurlingLp
open Quasiconformal.HolomorphicBeltrami Quasiconformal.BeltramiHomeo
open Quasiconformal.Straightening

noncomputable section
variable {f : ℂ → ℂ} {U V S T W : Set ℂ} {p t : ℂ × ℂ} {D : Set (ℂ × ℂ)}
  {P Δ : ℂ × ℂ → ℂ → ℂ} {Φ Ψ : OriPresDiffeo}
variable {w : ℂ} {H : ℂ ≃ₜ ℂ} {R k : ℝ} {B : BeltramiL2}


/-- Use the whole plane as the ambient target. The exterior is exactly
exit level zero, so no further case split in the coefficient is needed. -/
def pull (f : ℂ → ℂ) (S : Set ℂ) (Φ : OriPresDiffeo) : ℂ → ℂ :=
  dhPullback f S univ (beltramiOfDiffeo Φ)

lemma pull_outside {x : ℂ} (l : x ∉ S) :
    pull f S Φ x = beltramiOfDiffeo Φ x :=
  dhPullback_eq_on_zero ⟨mem_univ _,l⟩

lemma pull_zero (d : Frame f U S Φ.toHomeomorph) (z : ℂ) (m : z ∈ Renorm.filled f U) :
    pull f S Φ z = 0 := by
  apply dhPullback_zero_on_filled
  exact fun n ↦ d.contains (Renorm.Envelope.repeat_filled m n)

lemma pull_interior (q : Renorm.QuadraticLike f U V)
    (d : Frame f U S Φ.toHomeomorph) (x) (i : x ∈ S) :
    pull f S Φ (f x) * conj (deriv f x) = pull f S Φ x * deriv f x :=
  dhPullback_invariant_everywhere d.open_disk (subset_univ S)
    (q.analytic.differentiableOn.mono (subset_closure.trans d.compact))
    (mapsTo_univ f S) i

lemma pull_data (q : Renorm.QuadraticLike f U V)
    (d : Frame f U S Φ.toHomeomorph)
    (j : 2 < R) (l : ∀ z, R ≤ ‖z‖ → Φ z = z)
    (a : 0 ≤ k) (b : k < 1) (v : ∀ z, ‖beltramiOfDiffeo Φ z‖ ≤ k) :
    ∃ B : BeltramiL2, B.μ = pull f S Φ ∧ B.k = k ∧
      ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0 := by
  have s (z) (m : z ∉ closedBall (0:ℂ) R) : pull f S Φ z = 0 := by
    have h : R < ‖z‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr m)
    have u : z ∉ S := by
      intro i
      have t : Φ z ∈ ball (0:ℂ) 2 := d.round ▸ mem_image_of_mem _ i
      rw [l z h.le] at t
      exact (j.trans h).not_gt (mem_ball_zero_iff.mp t)
    rw [pull_outside u]
    exact beltramiOfDiffeo_zero_outside Φ l h
  have i : Measurable (pull f S Φ) :=
    dhPullback_measurable d.open_disk isOpen_univ
      (q.analytic.differentiableOn.mono (subset_closure.trans d.compact))
      (beltramiOfDiffeo_continuous Φ).measurable
  obtain ⟨B,e,g,_⟩ := beltrami_of_finite_area_support i.aestronglyMeasurable
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne a b
    (Eventually.of_forall (dhPullback_norm_le a (fun z _ ↦ v z))) (Eventually.of_forall s)
  exact ⟨B,e,g,e.symm ▸ s⟩


lemma boundary_zero (d : Frame f U S Φ.toHomeomorph) : volume (frontier S) = 0 := by
  have e : frontier S = Φ.toHomeomorph.symm '' sphere (0:ℂ) 2 := by
    rw [← frontier_ball (0:ℂ) (by norm_num : (2:ℝ) ≠ 0),← d.round,
      ← Φ.toHomeomorph.image_frontier,image_image]
    simp
  rw [e]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (Φ.contDiff_symm_one.differentiable one_ne_zero).differentiableOn
    (volume_sphere_zero 2)

lemma entire_plane (q : Renorm.QuadraticLike f U V)
    (d : Frame f U S Φ.toHomeomorph) (e : B.μ = pull f S Φ)
    {p : ℝ} (j : 2 < p) (l : p ≤ 4) (r : 0 < R) (v : B.k * beurlingLpBound p < 1)
    (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (a : ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) :
    Differentiable ℂ (fun w ↦ H (plane f S Φ.toHomeomorph (H.symm w))) := by
  have m (z : ℂ) (i : z ∉ S) : Φ z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (outside d i))
  have c : ContDiff ℝ 1 (outer Φ.toHomeomorph) :=
    Φ.contDiff_symm_one.comp (Φ.contDiff_one.pow 2)
  refine stoilow_glued_holomorphic_on_C B j l r v (Eventually.of_forall s)
    H a q.open_source d.open_disk d.compact (boundary_zero d)
    (plane_continuous q d) q.analytic.differentiableOn c (fun _ i ↦ by simp [plane,i])
    (fun _ i ↦ by simp [plane,i]) ?_ ?_ ?_ ?_
  · rw [e]
    exact pull_interior q d
  · intro z i
    rw [e,pull_outside i,pull_outside (progress d i).1]
    exact beltramiOfDiffeo_invariant_sq_conj Φ (m z i)
  · intro z i
    apply Trail.regular q (d.compact (frontier_subset_closure i))
    intro h
    rw [d.open_disk.frontier_eq] at i
    exact i.2 (h.symm ▸ d.critical)
  exact fun z i ↦ det_sq_conj_pos Φ (m z i)


/-- Prescribe the annular coordinate instead of choosing it from an
existence statement separately at each parameter. -/
theorem solve_frame (q : Renorm.QuadraticLike f U V)
    (d : Frame f U S Φ.toHomeomorph)
    (j : 2 < R) (l : ∀ z, R ≤ ‖z‖ → Φ z = z)
    (a : 0 ≤ k) (b : k < 1) (v : ∀ z, ‖beltramiOfDiffeo Φ z‖ ≤ k) :
    ∃ (H : ℂ ≃ₜ ℂ) (B : BeltramiL2), B.μ = pull f S Φ ∧ B.k = k ∧
      (∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) ∧
      (∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) ∧
      Model f U S Φ.toHomeomorph H (H (f 0)) := by
  obtain ⟨B,e,g,s⟩ := pull_data q d j l a b v
  have r : 0 < R := by linarith
  obtain ⟨H,p,u,t,o,y,_,_,n,i⟩ :=
    beltrami_mrmt_bimeasurableNullHomeo B r (Eventually.of_forall s)
  have h (z) (m : z ∈ Renorm.filled f U) : B.μ z = 0 := by rw [e];exact pull_zero d z m
  have m : ∀ᶠ z in cocompact ℂ, Φ z = z :=
    (tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)).mono l
  have c := i (interior (Renorm.filled f U)) isOpen_interior
    (Eventually.of_forall fun z f ↦ h z (interior_subset f))
  exact ⟨H,B,e,g,s,y,model q d m
    (principal_solution B (b:=0) r s h (fun z ↦ by rw [add_zero,y])) n c
    (entire_plane q d e u t r o s y)⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.solve_frame
