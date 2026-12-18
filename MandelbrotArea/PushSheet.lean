module

public import MandelbrotArea.PushMove
public import MandelbrotArea.QuadraticArea
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Change of variables on one sheet of the quadratic polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

open ReturnJet.QuadraticArea

@[expose] public def source (c : ℂ) := side ∩ quad c ⁻¹' ball (0:ℂ) 4

public lemma measurable (c : ℂ) : MeasurableSet (source c) :=
  split_measurable.inter (measurableSet_ball.preimage
    (show Continuous (quad c) from continuous_iff_continuousAt.mpr fun z ↦ (quad_deriv c z).continuousAt).measurable)

public lemma injective (c : ℂ) : InjOn (quad c) (source c) :=
  fun _ u _ v e ↦ split_inj e (iff_of_true u.1 v.1)

public lemma central (h : ‖c‖ ≤ 2) : source c ⊆ ball 0 4 := by
  intro z l
  have v := mem_ball_zero_iff.mp l.2
  have a := norm_sub_le (quad c z) c
  rw [quad,add_sub_cancel_right,norm_pow] at a
  rw [mem_ball_zero_iff]
  unfold quad at *
  nlinarith

public lemma halves (z : ℂ) : z ∈ side ∨ -z ∈ side := by
  simp only [side,mem_union,mem_inter_iff,mem_ofPred_eq,Complex.neg_re,Complex.neg_im]
  rcases lt_trichotomy z.re 0 with a|a|a
  · exact Or.inr (Or.inl (by linarith))
  · rcases le_total 0 z.im with b|b
    · exact Or.inl (Or.inr ⟨a,b⟩)
    · exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)
  · exact Or.inl (Or.inl a)

public theorem image (c : ℂ) : quad c '' source c = ball 0 4 := by
  refine Subset.antisymm (by rintro _ ⟨z,h,rfl⟩; exact h.2) ?_
  intro y t
  obtain ⟨z,w⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < (2:ℕ))
  have u : quad c z = y := by rw [quad,w,sub_add_cancel]
  have v : quad c (-z) = y := by rw [quad,neg_sq]; exact u
  rcases halves z with b|b
  · exact ⟨z,⟨b,show quad c z ∈ ball (0:ℂ) 4 by rwa [u]⟩,u⟩
  · exact ⟨-z,⟨b,show quad c (-z) ∈ ball (0:ℂ) 4 by rwa [v]⟩,v⟩

public lemma disjoint (c : ℂ) : AEDisjoint volume (source c) (Neg.neg ⁻¹' source c) := by
  apply measure_mono_null _ (measure_singleton (μ:=volume) (0:ℂ))
  intro z h
  have b := injective c h.1 (show -z ∈ source c from h.2)
    (by rw [quad,quad,neg_sq])
  apply mem_singleton_iff.mpr
  linear_combination (1/2:ℂ) * b

public theorem jacobian (c : ℂ) (u : IntegrableOn f (ball 0 4)) :
    IntegrableOn (fun z ↦ ‖(2*z)^2‖ * f (quad c z)) (source c) ∧
    (∫ z in source c, ‖(2*z)^2‖ * f (quad c z)) = ∫ z in ball 0 4, f z := by
  have d : ∀ z ∈ source c, HasFDerivWithinAt (quad c) (fderiv ℝ (quad c) z) (source c) z :=
    fun z _ ↦ ((quad_deriv c z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← image c] at u ⊢
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurable c) d (injective c)] at u
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurable c) d (injective c)]
  simp only [Complex.fderiv_det (quad_deriv c _).differentiableAt,abs_sq,smul_eq_mul,
    (quad_deriv c _).deriv,norm_pow] at u ⊢
  exact ⟨u,trivial⟩

end
end MandelbrotArea.Periods.Pushforward
