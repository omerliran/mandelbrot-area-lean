import Regular
import MandelbrotArea.SeamLiftInitial

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Parapuzzle.Gluing
open Renorm Corridor Seam
open Quasiconformal.SmoothAnnulusDiffeo
open Quasiconformal.Beltrami Quasiconformal.Cauchy Quasiconformal.BeurlingLp
open Quasiconformal.HolomorphicBeltrami Quasiconformal.BeltramiHomeo
open Quasiconformal.Straightening

noncomputable section
variable {f : ℂ → ℂ} {U V S T W : Set ℂ} {p t : ℂ × ℂ} {D : Set (ℂ × ℂ)}
  {P Δ : ℂ × ℂ → ℂ → ℂ} {Φ Ψ : OriPresDiffeo}

/-- The inverse belongs to the same class of compactly supported
orientation-preserving diffeomorphisms. -/
def inverse (A : OriPresDiffeo) : OriPresDiffeo where
  toHomeomorph := A.toHomeomorph.symm
  contDiff := A.contDiff_symm
  contDiff_symm := A.contDiff
  support_bound := by
    obtain ⟨R,p,h⟩ := A.support_bound
    exact ⟨R,p,fun z v ↦ A.symm_eq_self_of_eq_self (h z v)⟩
  det_pos := by
    intro z
    let J := A.toHomeomorph.symm
    have a := (A.contDiff_one.differentiable one_ne_zero (J z)).hasFDerivAt
    have b := (A.contDiff_symm_one.differentiable one_ne_zero z).hasFDerivAt
    have h := (a.comp z b).fderiv
    have e : (A.toHomeomorph : ℂ → ℂ) ∘ A.toHomeomorph.symm = id := by
      funext x
      exact A.toHomeomorph.apply_symm_apply x
    rw [e,fderiv_id] at h
    have v : (1:ℝ) = (fderiv ℝ A (J z)).det * (fderiv ℝ J z).det := by
      have k := congrArg (fun x : ℂ →L[ℝ] ℂ ↦ x.det) h
      change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.det ((fderiv ℝ A (J z)).toLinearMap.comp (fderiv ℝ J z).toLinearMap) at k
      rw [LinearMap.det_id,LinearMap.det_comp] at k
      exact k
    exact pos_of_mul_pos_right (v ▸ zero_lt_one) (A.det_pos (J z)).le

/-- One initial frame for a connected member. -/
theorem initial_frame (q : Renorm.QuadraticLike f U V) :
    ∃ (S : Set ℂ) (Φ : OriPresDiffeo), Frame f U S Φ.toHomeomorph ∧
      ∀ z ∈ closure U, ‖Φ z‖ < 4 := by
  obtain ⟨φ,ψ,u,v,z,d⟩ := q.degree_two
  obtain ⟨a,b,R,Φ,_,_,l,m,e,_,j,_,g,h,k,i⟩ :=
    nested_diskMaps_annulus_diffeo q.relatively_compact q.inside
      u.analytic u.bij v.analytic v.bij v.openImage
  subst a
  exact ⟨_,Φ,frame_of_disks u v z d l m j i h k g⟩

/-- All members use the same exterior labels. The relative change of
coordinates is supported in a fixed disk and is holomorphic as a
function of the parameter at each fixed dynamical point. -/
theorem moving_frames (d : Region P D W T) (m : p ∈ D)
    (h : (0:ℂ) ∈ Renorm.filled (P p) W) :
    ∃ (S : Set ℂ) (Φ : OriPresDiffeo) (Δ : ℂ × ℂ → ℂ → ℂ)
        (J : ℂ × ℂ → OriPresDiffeo),
      (∀ z, J p z = z) ∧ (∀ z, Δ p z = 0) ∧
      ∀ᶠ t in 𝓝 p, t ∈ D ∧ Move P p W T S Δ t ∧
        (∀ z, J t z = z + Δ t z) ∧
        Frame (P t) (W ∩ P t ⁻¹' T) (J t '' S)
          ((Φ.comp (inverse (J t))).toHomeomorph) := by
  obtain ⟨S,Φ,b,j⟩ := initial_frame (d.fiber _ m)
  have l := b.contains
  rw [d.filled_eq] at l
  obtain ⟨Δ,z,y⟩ := prepare d m h b.open_disk l b.compact (b.exits j)
  obtain ⟨B,k⟩ := d.compact.isBounded.exists_norm_le
  let R := max B 0 + 1
  have r : 0 < R := by unfold R; linarith [le_max_right B 0]
  have u (t) : ∃ A : OriPresDiffeo, Move P p W T S Δ t → ∀ z, A z = z + Δ t z := by
    by_cases a : Move P p W T S Δ t
    · have s (z) (i : R ≤ ‖z‖) : Δ t z = 0 := by
        apply a.support
        intro c
        unfold R at i
        linarith [k z (subset_closure c.1),le_max_left B 0]
      exact ⟨perturbation_diffeo r a.smooth a.norm s,fun _ _ ↦ rfl⟩
    exact ⟨OriPresDiffeo.id,fun h ↦ (a h).elim⟩
  choose J v using u
  refine ⟨S,Φ,Δ,J,fun x ↦ by rw [v p y.self_of_nhds,z,add_zero],z,?_⟩
  filter_upwards [d.domain.eventually_mem m,y] with t i g
  exact ⟨i,g,v t g,b.transport d j g (J t).toHomeomorph (v t g)⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.initial_frame
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.moving_frames
