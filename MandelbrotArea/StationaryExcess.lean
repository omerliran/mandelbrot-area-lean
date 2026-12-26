module

public import MandelbrotArea.PushGain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Ray.Misc.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Mass excess for a stationary quadratic differential

On a full preimage the two sheets have the same triangle defect.
Integration on one sheet identifies this defect with the excess of
the source mass over the target mass.
-/

open Set MeasureTheory

namespace MandelbrotArea.Periods.Stationary
noncomputable section

open ReturnJet.QuadraticArea

@[expose] public def loss (Q : ℂ → ℂ) (x : ℂ) : ℝ :=
  ‖Q x‖ + ‖Q (-x)‖ - ‖Q x + Q (-x)‖

public lemma loss_nn (Q : ℂ → ℂ) (x : ℂ) : 0 ≤ loss Q x :=
  sub_nonneg.mpr (norm_add_le _ _)

private lemma symmetric (c : ℂ) (T : Set ℂ) :
    Neg.neg ⁻¹' (quad c ⁻¹' T) = quad c ⁻¹' T := by
  ext z
  simp only [mem_preimage, quad, neg_sq]

private lemma split_integral {c : ℂ} {T : Set ℂ} {f : ℂ → ℝ}
    (m : MeasurableSet T) (u : IntegrableOn f (quad c ⁻¹' T)) :
    (∫ x in side ∩ quad c ⁻¹' T, f x + f (-x)) = ∫ x in quad c ⁻¹' T, f x := by
  let D := side ∩ quad c ⁻¹' T
  have md : MeasurableSet D := split_measurable.inter (m.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (quad_deriv c z).continuousAt).measurable)
  have p : D ⊆ quad c ⁻¹' T := inter_subset_right
  have r : Neg.neg ⁻¹' D ⊆ quad c ⁻¹' T := by
    rw [← symmetric c T]
    exact preimage_mono p
  have t : D ∪ Neg.neg ⁻¹' D = quad c ⁻¹' T := by
    refine Subset.antisymm (union_subset p r) ?_
    intro z h
    rcases Pushforward.halves z with e | e
    · exact Or.inl ⟨e,h⟩
    · rw [← symmetric c T] at h
      exact Or.inr ⟨e,h⟩
  have d : AEDisjoint volume D (Neg.neg ⁻¹' D) := by
    apply measure_mono_null _ (measure_singleton (μ := volume) (0 : ℂ))
    intro z h
    have e : z = -z := split_inj (c := c) (by rw [quad,quad,neg_sq])
      (iff_of_true h.1.1 h.2.1)
    apply mem_singleton_iff.mpr
    linear_combination (1/2 : ℂ) * e
  have b : IntegrableOn (fun z ↦ f (-z)) (quad c ⁻¹' T) := by
    rw [← symmetric c T]
    exact u.comp_neg
  have y := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding (fun z ↦ f (-z)) D
  simp only [neg_neg] at y
  rw [integral_add (u.mono_set p) (b.mono_set p), ← y,
    ← setIntegral_union₀ d (md.preimage measurable_neg).nullMeasurableSet
      (u.mono_set p) (u.mono_set r), t]

private lemma sheet (c : ℂ) {T : Set ℂ} {f : ℂ → ℝ}
    (m : MeasurableSet T) (v : IntegrableOn f T) :
    IntegrableOn (fun z ↦ ‖(2*z)^2‖ * f (quad c z)) (side ∩ quad c ⁻¹' T) ∧
    (∫ z in side ∩ quad c ⁻¹' T, ‖(2*z)^2‖ * f (quad c z)) = ∫ z in T, f z := by
  let D := side ∩ quad c ⁻¹' T
  have md : MeasurableSet D := split_measurable.inter (m.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (quad_deriv c z).continuousAt).measurable)
  have i : InjOn (quad c) D := fun _ a _ b e ↦ split_inj e (iff_of_true a.1 b.1)
  have im : quad c '' D = T := by
    refine Subset.antisymm (by rintro _ ⟨z,h,rfl⟩; exact h.2) ?_
    intro y h
    obtain ⟨z,w⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < (2:ℕ))
    have a : quad c z = y := by rw [quad,w,sub_add_cancel]
    have b : quad c (-z) = y := by rw [quad,neg_sq]; exact a
    rcases Pushforward.halves z with e | e
    · exact ⟨z,⟨e,show quad c z ∈ T by rwa [a]⟩,a⟩
    · exact ⟨-z,⟨e,show quad c (-z) ∈ T by rwa [b]⟩,b⟩
  have d : ∀ z ∈ D, HasFDerivWithinAt (quad c) (fderiv ℝ (quad c) z) D z :=
    fun z _ ↦ ((quad_deriv c z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have v' : IntegrableOn f (quad c '' D) := im.symm ▸ v
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md d i] at v'
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume md d i f
  rw [im] at eq
  simp only [Complex.fderiv_det (quad_deriv c _).differentiableAt, abs_sq, smul_eq_mul,
    (quad_deriv c _).deriv, norm_pow] at v' eq ⊢
  exact ⟨v',eq.symm⟩

/-- For a stationary differential the full preimage counts the triangle
defect twice, once at each of the two reflected points. -/
public theorem excess {c : ℂ} {Q : ℂ → ℂ} {T : Set ℂ}
    (s : Pushforward.Sends c Q Q) (m : MeasurableSet T)
    (v : IntegrableOn Q T) (u : IntegrableOn Q (quad c ⁻¹' T)) :
    IntegrableOn (loss Q) (quad c ⁻¹' T) ∧
    (∫ x in quad c ⁻¹' T, loss Q x) =
      2 * ((∫ x in quad c ⁻¹' T, ‖Q x‖) - ∫ x in T, ‖Q x‖) := by
  have b : IntegrableOn (fun x ↦ Q (-x)) (quad c ⁻¹' T) := by
    rw [← symmetric c T]
    exact u.comp_neg
  have a : IntegrableOn (fun x ↦ ‖Q x‖ + ‖Q (-x)‖) (quad c ⁻¹' T) := u.norm.add b.norm
  have l : IntegrableOn (loss Q) (quad c ⁻¹' T) := a.sub (u.add b).norm
  refine ⟨l,?_⟩
  have e (x : ℂ) : loss Q (-x) = loss Q x := by
    rw [loss,loss,neg_neg,add_comm ‖Q (-x)‖,add_comm (Q (-x))]
  have h := split_integral m l
  simp only [e] at h
  have p : side ∩ quad c ⁻¹' T ⊆ quad c ⁻¹' T := inter_subset_right
  obtain ⟨j,w⟩ := sheet c m v.norm
  rw [← h, integral_add (l.mono_set p) (l.mono_set p), ← two_mul,
    ← split_integral m u.norm, ← w, ← integral_sub (a.mono_set p) j]
  congr 1
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [s] with x hx
  rw [loss,hx,norm_mul]

end
end MandelbrotArea.Periods.Stationary
