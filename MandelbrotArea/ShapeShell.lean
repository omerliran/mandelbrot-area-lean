module

public import MandelbrotArea.ShapeOutside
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
Quantitative area stability for holomorphic perturbations of the main cardioid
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

private lemma curve_deriv (z : ℂ) : HasDerivAt Interior.parameter (1/2 - z/2) z := by
  refine (((hasDerivAt_id' z).div_const 2).fun_sub
    ((hasDerivAt_pow 2 z).div_const 4)).congr_deriv ?_
  push_cast
  ring

public lemma edge_bound (q : δ < 1) :
    volume (edge δ) ≤ ENNReal.ofReal 4 * volume (shell δ) := by
  have m : MeasurableSet (shell δ) := measurableSet_ball.diff measurableSet_ball
  have g : ∀ x ∈ shell δ, HasFDerivWithinAt Interior.parameter
      (fderiv ℝ Interior.parameter x) (shell δ) x :=
    fun x _ ↦ ((curve_deriv x).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume m g).trans ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' m ?_
  intro z hz
  simp only [Complex.fderiv_det (curve_deriv z).differentiableAt,abs_sq,(curve_deriv z).deriv]
  apply ENNReal.ofReal_le_ofReal
  have a := norm_sub_le ((1:ℂ)/2) (z/2)
  rw [norm_div,norm_div,norm_one,Complex.norm_two] at a
  have b : ‖1/2 - z/2‖ ≤ 2 := by linarith only [a,q,mem_ball_zero_iff.mp hz.1]
  nlinarith only [b,norm_nonneg ((1:ℂ)/2 - z/2)]

public lemma edge_area (p : 0 < δ) (q : δ < 1) :
    volume (edge δ) ≠ ⊤ ∧ volume.real (edge δ) ≤ 16*π*δ := by
  have a : ENNReal.ofReal 4 * volume (shell δ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  have v := ENNReal.toReal_mono a (edge_bound q)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at v
  refine ⟨(lt_of_le_of_lt (edge_bound q) (lt_top_iff_ne_top.mpr a)).ne, v.trans ?_⟩
  have b (r : ℝ) (h : 0 < r) : volume.real (ball (0:ℂ) r) = r^2*π := by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal h.le,ENNReal.coe_toReal,NNReal.coe_real_pi]
  change 4 * volume.real (shell δ) ≤ _
  rw [shell,measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne,b _ (by linarith),b _ (by linarith)]
  exact le_of_eq (by ring)

public theorem area_stability (p : 0 < δ) (q : δ < 1) (u : AnalyticOnNhd ℂ F (ball 0 1))
    (v : NearCurve F δ) :
    |volume.real (F '' ball 0 1) - 3*π/8| ≤ 16*π*δ := by
  obtain ⟨l,r⟩ := sandwich p q u v
  obtain ⟨m,b⟩ := edge_area p q
  have t := measure_union_ne_top
    (measure_ne_top_of_subset Interior.cardioid_subset Interior.finite_M) m
  have h := measure_union_ne_top (measure_ne_top_of_subset l t) m
  rw [← Interior.cardioid_area]
  have x := (measureReal_mono l t).trans (measureReal_union_le _ _)
  have y := (measureReal_mono r h).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith only [y,b], by linarith only [x,b]⟩

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
