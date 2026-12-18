module

public import MandelbrotArea.QuadCutComparison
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
# A planar mean that reads one Laurent coefficient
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

@[expose] public def probe (z : ℂ) := z - conj z

@[expose] public def test (a : ℂ) (F : ℂ → ℂ) (z : ℂ) := probe z * (a/z + F z)

public lemma inverse_mean (r : ℝ) (a : ℂ) :
    Real.circleAverage (fun z ↦ a/z^2) 0 r = 0 := by
  have d : Differentiable ℂ (fun z : ℂ ↦ a/(r:ℂ)^2 * z^2) := by fun_prop
  rw [Real.circleAverage_eq_circleAverage_zero_one,← Real.circleAverage_zero_one_congr_inv]
  refine (Real.circleAverage_congr_sphere (f₂:=fun z ↦ a/(r:ℂ)^2*z^2) ?_).trans
    ((d.diffContOnCl.circleAverage).trans (by norm_num))
  intro z m
  simp only [add_zero,mul_pow,inv_pow,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

public lemma test_average (p : 0 < r) (d : AnalyticOnNhd ℂ F (closedBall 0 r))
    (m : F 0 = 0) (v : deriv F 0 = 0) (a : ℂ) :
    Real.circleAverage (test a F) 0 r = a := by
  let P := fun z ↦ a + z*F z - (r:ℂ)^2*dslope F 0 z
  have t : AnalyticOnNhd ℂ P (closedBall 0 r) := fun z e ↦
    (analyticAt_const.add (analyticAt_id.mul (d z e))).sub (analyticAt_const.mul (d z e).dslope)
  have l : Real.circleAverage P 0 r = a := by
    refine DiffContOnCl.circleAverage (show DiffContOnCl ℂ P (ball 0 |r|) from ?_) |>.trans ?_
    · rw [abs_of_pos p]
      exact (t.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl
    · simp [P,dslope_same,v]
  have j : CircleIntegrable P 0 r :=
    (t.continuousOn.mono sphere_subset_closedBall).circleIntegrable p.le
  have e : CircleIntegrable (fun z : ℂ ↦ (r:ℂ)^2*a/z^2) 0 r := by
    apply ContinuousOn.circleIntegrable p.le
    apply continuousOn_const.div (by fun_prop)
    intro z h
    exact pow_ne_zero _ (by rintro rfl; exact p.ne (by simpa using h))
  have b := Real.circleAverage_fun_sub j e
  rw [l,inverse_mean r,sub_zero] at b
  refine (Real.circleAverage_congr_sphere ?_).trans b
  intro z h
  have y : ‖z‖ = r := by rwa [mem_sphere,dist_zero_right,abs_of_pos p] at h
  have o : z ≠ 0 := norm_pos_iff.mp (y.symm ▸ p)
  have k : conj z = (r:ℂ)^2/z := by
    rw [eq_div_iff o,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,y,Complex.ofReal_pow]
  simp only [test,probe,P,k,dslope_of_ne F o,slope_def_field,m,sub_zero]
  field_simp
  ring

public lemma test_continuous (d : AnalyticOnNhd ℂ F (closedBall 0 4)) (a : ℂ) :
    ContinuousOn (test a F) closedBand := by
  have u : closedBand ⊆ closedBall (0:ℂ) 4 := fun _ e ↦ mem_closedBall_zero_iff.mpr e.2
  unfold test probe
  refine Continuous.continuousOn (by fun_prop) |>.mul
    ((continuousOn_const.div continuousOn_id ?_).add (d.continuousOn.mono u))
  intro z m
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) m.1)

public theorem read (d : AnalyticOnNhd ℂ F (closedBall 0 4))
    (m : F 0 = 0) (v : deriv F 0 = 0) (a : ℂ) :
    (∫ z in band, test a F z) = (7*π) • a := by
  apply band_constant (test_continuous d _)
  intro r l
  exact test_average (lt_trans (by norm_num) l.1) (d.mono (closedBall_subset_closedBall l.2.le)) m v a

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
