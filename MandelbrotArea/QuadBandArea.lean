module

public import MandelbrotArea.QuadBandLower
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
import Ray.Koebe.DiskArea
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
# Transport of the cancellation integral by complex dilation
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

@[expose] public def zone (r R : ℝ) := {z : ℂ | ‖z‖ ∈ Ioo r R}

public lemma zone_measurable (r R : ℝ) : MeasurableSet (zone r R) :=
  measurableSet_Ioo.preimage continuous_norm.measurable

public lemma zone_mono (p : r ≤ t) (q : T ≤ R) : zone t T ⊆ zone r R :=
  fun _ e ↦ ⟨p.trans_lt e.1,e.2.trans_le q⟩

public lemma zone_disjoint (l : R ≤ t) : Disjoint (zone r R) (zone t T) :=
  disjoint_left.mpr (fun _ h g ↦ (h.2.trans_le l).not_ge g.1.le)

public lemma image (p : v ≠ 0) (r R : ℝ) :
    (fun z ↦ v*z) '' zone r R = zone (‖v‖*r) (‖v‖*R) := by
  have j := norm_pos_iff.mpr p
  ext z
  constructor
  · rintro ⟨y,m,rfl⟩
    change ‖v*y‖ ∈ Ioo _ _
    rw [norm_mul]
    exact ⟨(mul_lt_mul_iff_right₀ j).mpr m.1,(mul_lt_mul_iff_right₀ j).mpr m.2⟩
  · intro m
    refine ⟨z/v,?_,mul_div_cancel₀ _ p⟩
    change ‖z/v‖ ∈ Ioo _ _
    rw [norm_div,mem_Ioo,lt_div_iff₀ j,div_lt_iff₀ j,mul_comm r,mul_comm R]
    exact m

public lemma area_dilate (p : v ≠ 0) (r R : ℝ) (F : ℂ → ℝ) :
    (∫ z in zone (‖v‖*r) (‖v‖*R), F z) = ‖v‖^2 * ∫ z in zone r R, F (v*z) := by
  have d (z : ℂ) : HasDerivAt (fun z ↦ v*z) v z := by simpa using (hasDerivAt_id' z).const_mul v
  have f : ∀ z ∈ zone r R, HasFDerivWithinAt (fun z ↦ v*z)
      (fderiv ℝ (fun z ↦ v*z) z) (zone r R) z :=
    fun z _ ↦ ((d z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have k : InjOn (fun z ↦ v*z) (zone r R) := fun _ _ _ _ h ↦ mul_left_cancel₀ p h
  rw [← image p,integral_image_eq_integral_abs_det_fderiv_smul volume (zone_measurable _ _) f k]
  simp only [Complex.fderiv_det (d _).differentiableAt,abs_sq,smul_eq_mul,(d _).deriv,
    integral_const_mul]

public lemma cost_scale (p : v ≠ 0) (r R : ℝ) (F : ℂ → ℂ) (x : ℂ) :
    ‖v‖^2 * (∫ z in zone r R, Cutoff.loss (fun z ↦ x * F (v*z)) z) =
    ‖x‖ * (∫ z in zone (‖v‖*r) (‖v‖*R), Cutoff.loss F z) := by
  have e (z) : Cutoff.loss (fun z ↦ x * F (v*z)) z = ‖x‖ * Cutoff.loss F (v*z) := by
    simp only [Cutoff.loss,mul_neg,← mul_add,norm_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul,area_dilate p]
  ring

public lemma cost_band (p : 0 < t) (F : ℂ → ℂ) :
    (∫ z in zone (3*t) (4*t), Cutoff.loss F z) =
      t^2 * ∫ z in band, Cutoff.loss (dilate F t) z := by
  have e := area_dilate (Complex.ofReal_ne_zero.mpr p.ne') 3 4 (Cutoff.loss F)
  rw [Complex.norm_real,Real.norm_of_nonneg p.le,mul_comm t 3,mul_comm t 4] at e
  simpa only [zone,Pushforward.band,Cutoff.loss,dilate,mul_neg] using e

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
