module

public import MandelbrotArea.StripFluxBasic
import Ray.Misc.Complex

/-!
# Change of variables for flux on a half-cylinder
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {V : Set ℂ} {f : ℂ → ℂ}

/-- A holomorphic change of variables for physical densities and fields.
The chart need only be injective on the chosen measurable set. -/
public theorem integral_holomorphic_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : MeasurableSet V) (a : ∀ z ∈ V, DifferentiableAt ℂ f z)
    (u : InjOn f V) (g : ℂ → E) :
    (∫ z in f '' V, g z) = ∫ w in V, (‖deriv f w‖^2 : ℝ) • g (f w) := by
  have j (z : ℂ) (i : z ∈ V) : HasFDerivWithinAt f (fderiv ℝ f z) V z :=
    ((a z i).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume m j u]
  apply setIntegral_congr_fun m
  intro z i
  simp only [Complex.fderiv_det (a z i), abs_sq]

public theorem Layout.lower_pull (S : Layout Idx) (i : Idx) (B : ℂ → ℂ)
    (a : ∀ z, ContDiffAt ℝ 1 B z) :
    (∫ z in S.lower i, Faber.bar B z) =
      ∫ w in window (S.width i) (1/2), Faber.bar (Faber.pull (S.strip i) B) w := by
  have r (z : ℂ) (j : z ∈ window (S.width i) (1/2)) : AnalyticAt ℂ (S.strip i) z :=
    S.strip_reg i z (band_thin (by norm_num) j.1)
  rw [← (S.embed i).image_eq, integral_holomorphic_image (window_meas _ _)
    (fun z j => (r z j).differentiableAt) (S.embed i).injOn]
  apply setIntegral_congr_fun (window_meas _ _)
  intro w j
  exact (Faber.pull_formula ((a _).differentiableAt one_ne_zero) (r w j)).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
