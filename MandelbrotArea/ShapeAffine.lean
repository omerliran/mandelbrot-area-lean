module

public import MandelbrotArea.ShapeShell
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Ray.Misc.Complex
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Area of a component in coordinates normalized by half the multiplier derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

public lemma slope_ne (H : ↑components) : slope H ≠ 0 := by
  rw [← norm_pos_iff,modulus]
  exact jac_pos H

public lemma slope_eq (H : ↑components) :
    slope H = centerDerivative (central H).val (period H-1) := by
  rw [slope,quotient,dslope_same]
  let n := period H-1
  have v : period H = n+1 := (Nat.sub_add_cancel (period_pos H)).symm
  have e : atPeriod H = fun z ↦ dyn z (n+1) := by unfold atPeriod; rw [v]
  rw [e,next_change,show critical n (central H) = 0 from (central_hit H).hit,
    zero_mul,add_zero,mul_comm (deriv _ _),← mul_assoc]
  rfl

@[expose] public def project (H : ↑components) (z : ℂ) := coord H z/2

public lemma project_inj (H : ↑components) : Injective (project H) := by
  intro z y a
  unfold project coord at a
  exact sub_left_inj.mp (mul_right_cancel₀ (slope_ne H)
    ((div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp a))

public lemma project_deriv (H : ↑components) (z : ℂ) :
    HasDerivAt (project H) (slope H/2) z := by
  refine ((((hasDerivAt_id' z).sub_const (central H).val).mul_const (slope H)).div_const 2
    ).congr_deriv ?_
  rw [one_mul]

public lemma project_volume (H : ↑components) {S : Set ℂ} (m : MeasurableSet S) :
    volume.real (project H '' S) = jac H ^ 2 / 4 * volume.real S := by
  have i : (∫ _ in project H '' S, (1:ℝ)) = volume.real (project H '' S) := by simp
  have g : ∀ z ∈ S, HasFDerivWithinAt (project H) (fderiv ℝ (project H) z) S z :=
    fun z _ ↦ ((project_deriv H z).differentiableAt.restrictScalars ℝ
      ).hasFDerivAt.hasFDerivWithinAt
  rw [← i,integral_image_eq_integral_abs_det_fderiv_smul volume m g (project_inj H).injOn]
  simp only [Complex.fderiv_det (project_deriv H _).differentiableAt,abs_sq,smul_eq_mul,mul_one,
    (project_deriv H _).deriv,norm_div,Complex.norm_two,modulus,setIntegral_const]
  ring

public lemma project_area (H : ↑components) :
    volume.real (project H '' H.val) = jac H ^ 2 / 4 * volume.real H.val :=
  project_volume H (component_open H.property).measurableSet

@[expose] public def chart (H : ↑components) (z : ℂ) := base H z / 2

public lemma chart_analytic (H : ↑components) :
    AnalyticOnNhd ℂ (chart H) (ball 0 1) :=
  fun z hz ↦ (base_analytic H z hz).div analyticAt_const (by norm_num)

public lemma chart_image (H : ↑components) :
    chart H '' ball 0 1 = project H '' H.val := by
  rw [← Dirichlet.image H,image_image]
  rfl

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
