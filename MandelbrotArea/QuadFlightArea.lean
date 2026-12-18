module

public import MandelbrotArea.QuadFlightCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Misc.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Integrating one step of phase loss on an injective sheet
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
public lemma change (m : MeasurableSet U) (j : InjOn ((quad c)^[i]) U)
    (t : IntegrableOn ϕ (((quad c)^[i]) '' U)) :
    IntegrableOn (pull c i ϕ) U ∧
    (∫ z in U, pull c i ϕ z) = ∫ z in ((quad c)^[i]) '' U, ϕ z := by
  have h (z) : DifferentiableAt ℂ ((quad c)^[i]) z := (state c z i).2.differentiableAt
  have d : ∀ z ∈ U, HasFDerivWithinAt ((quad c)^[i])
      (fderiv ℝ ((quad c)^[i]) z) U z :=
    fun z _ ↦ ((h z).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have f := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m d j ϕ).mp t
  have g := integral_image_eq_integral_abs_det_fderiv_smul volume m d j ϕ
  simp only [Complex.fderiv_det (h _),abs_sq,smul_eq_mul,(state c _ i).2.deriv] at f g
  exact ⟨f,g.symm⟩

public lemma step (s : Pushforward.Sends c F (fun z ↦ F z - G z)) :
    localCost c F ≤ᵐ[volume] fun z ↦ Cutoff.loss F z + 2 * pull c 1 (fun w ↦ ‖G w‖) z := by
  filter_upwards [s] with z h
  have e : (2*z)^2 * F (quad c z) = F z + F (-z) + (2*z)^2 * G (quad c z) := by
    linear_combination -h
  simp only [localCost,deficit,e,Cutoff.loss,pull,iterate_one,mulAt,orbit,mul_one,
    show F z + F (-z) + (2*z)^2 * G (quad c z) - F z =
      F (-z) + (2*z)^2 * G (quad c z) by ring]
  have y := norm_add_le (F (-z)) ((2*z)^2 * G (quad c z))
  have u := norm_sub_norm_le (F z + F (-z)) (F z + F (-z) + (2*z)^2 * G (quad c z))
  rw [sub_add_cancel_left,norm_neg] at u
  rw [norm_mul,norm_pow] at u
  rw [norm_mul,norm_pow] at y
  linarith only [u,y]

public lemma transport (m : MeasurableSet U) (j : InjOn (quad c) U)
    (t : IntegrableOn F (quad c '' U)) :
    IntegrableOn (fun z ↦ (2*z)^2*F (quad c z)) U := by
  have h (z) := (quad_deriv c z).differentiableAt
  have d : ∀ z ∈ U, HasFDerivWithinAt (quad c) (fderiv ℝ (quad c) z) U z :=
    fun z _ ↦ ((h z).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have f := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m d j F).mp t
  simp only [Complex.fderiv_det (h _),abs_sq,(quad_deriv c _).deriv,Complex.real_smul] at f
  let p := fun z : ℂ ↦ (2*z)^2/(((‖2*z‖^2:ℝ):ℂ))
  have b : Measurable p := by unfold p; fun_prop
  have k : ∀ z : ℂ, ‖p z‖ ≤ 1 := by
    intro z
    simp only [p,norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),norm_pow]
    by_cases y : ‖2*z‖^2 = 0
    · rw [y]; norm_num
    rw [div_self y]
  refine (Integrable.bdd_mul f b.aestronglyMeasurable (Eventually.of_forall k)).congr ?_
  refine Eventually.of_forall fun z ↦ ?_
  change p z * ((↑(‖2*z‖^2:ℝ):ℂ) * F (quad c z)) = _
  by_cases y : z = 0
  · simp [y]
  have o : (↑(‖2*z‖^2:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (mul_ne_zero two_ne_zero y)))
  rw [← mul_assoc]
  unfold p
  rw [div_mul_cancel₀ _ o]

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
