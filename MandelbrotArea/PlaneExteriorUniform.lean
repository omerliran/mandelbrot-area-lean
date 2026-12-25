module

public import MandelbrotArea.RayMotion
public import MandelbrotArea.TraceSliceExterior
public import MandelbrotArea.MomentDbarPrincipal
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

/-!
# Uniform displacement in exterior Böttcher coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Outside
open Motion Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

public lemma finite_member (h : c ∈ M) : ‖c‖ ≤ 2 := by
  rw [M_eq_multibrot] at h
  simpa [mem_closedBall] using multibrot_subset_closedBall h

public lemma coord_far (h : c ∈ M) (k : 4 ≤ ‖z‖) :
    ‖z - (Julia.coord c z)⁻¹‖ ≤ 2 := by
  have l : 0 < ‖z‖ := by linarith
  have m : z ≠ 0 := norm_pos_iff.mp l
  set t := Julia.coord c z
  have v : 0 < ‖t‖ := (coord_norm c z).symm ▸ value_pos _ _
  have j : t ≠ 0 := norm_pos_iff.mp v
  have e : ‖t - z⁻¹‖ ≤ 0.943 * ‖z‖⁻¹ ^ 2 :=
    bottcher_approx_z 2 k ((finite_member h).trans (by linarith))
  have p : ‖t*z - 1‖ * ‖z‖ ≤ 1 := by
    rw [show t*z - 1 = (t - z⁻¹)*z by field_simp,norm_mul]
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at e
    linarith
  have q : 1 / 2 ≤ ‖t*z‖ := by
    have d := norm_sub_norm_le (1 : ℂ) (t*z)
    rw [norm_one,norm_sub_rev] at d
    nlinarith [mul_le_mul_of_nonneg_left k (norm_nonneg (t*z-1))]
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num) q)
  calc
    _ = ‖t*z-1‖ * ‖z‖ := by
      rw [← norm_mul,← norm_mul]
      congr 1
      field_simp
    _ ≤ _ := by linarith

public theorem coord_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ c ∈ M, ∀ z, ‖z - (Julia.coord c z)⁻¹‖ ≤ B := by
  have s : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  have d : Continuous (fun p : ℂ × ℂ ↦ value p.1 p.2) :=
    (Continuous.potential (superF 2)).comp
      (continuous_fst.prodMk (RiemannSphere.continuous_coe.comp continuous_snd))
  have u := d.inv₀ (fun p ↦ (value_pos _ _).ne')
  obtain ⟨C,l⟩ := (s.prod (isCompact_closedBall (0:ℂ) 4)).bddAbove_image u.continuousOn
  refine ⟨max 2 (4+C),by positivity,fun c h z ↦ ?_⟩
  rcases le_total 4 ‖z‖ with k|k
  · exact (coord_far h k).trans (le_max_left _ _)
  refine (norm_sub_le _ _).trans ((add_le_add k ?_).trans (le_max_right _ _))
  rw [norm_inv,coord_norm]
  exact l ⟨(c,z),⟨h,mem_closedBall.mpr (by simpa using k)⟩,rfl⟩

public theorem ray_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ a ∈ M, ∀ c ∈ M, ∀ z ∉ body a, ‖rayMotion a c z - z‖ ≤ B := by
  obtain ⟨B,p,u⟩ := coord_uniform
  refine ⟨B+B,by positivity,fun a s c t z r ↦ ?_⟩
  have l : value a z < (superF 2).p c := by
    rw [critical_height t]
    exact lt_of_le_of_ne (value_le _ _) (mt (body_iff s).mpr r)
  have v := u c t (rayMotion a c z)
  rw [rayMotion_coord l] at v
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add v (by rw [norm_sub_rev]; exact u a s z))

end Outside
end
end MandelbrotArea.Periods.Parapuzzle
