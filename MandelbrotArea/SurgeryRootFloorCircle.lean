module

public import MandelbrotArea.SurgeryRootFloorUniformTotal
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
# Controlling the values at many different points using one circle
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Real (circleAverage)

/-- For a family of analytic functions with bounded sum of norms on
one circle the same bound, doubled, applies even when the evaluation
point in the inner disk varies with the index. -/
public lemma separate_values {F : ℕ → ℂ → ℂ} {u : ℕ → ℂ} {I : Finset ℕ}
    (p : 0 < R) (h : ∀ i ∈ I, AnalyticOnNhd ℂ (F i) (closedBall c R))
    (b : ∀ z ∈ sphere c R, ∑ i ∈ I, ‖F i z‖ ≤ A)
    (d : ∀ i ∈ I, dist (u i) c ≤ R/2) :
    ∑ i ∈ I, ‖F i (u i)‖ ≤ 2*A := by
  let G := fun (i : ℕ) (z : ℂ) ↦ ((z-c)/(z-u i)) • F i z
  have S (i) (l : i ∈ I) (z) (Z : z ∈ sphere c R) : 0 < dist z (u i) ∧
      ‖G i z‖ ≤ 2*‖F i z‖ := by
    have X := dist_triangle z (u i) c
    rw [mem_sphere] at Z
    have Y : 0 < dist z (u i) := by linarith only [X,Z,d _ l,p]
    refine ⟨Y,?_⟩
    rw [show G i z = ((z-c)/(z-u i)) • F i z from rfl,norm_smul,
      norm_div,← dist_eq_norm,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ Y).mpr (by
      linarith only [X,Z,d i l])) (norm_nonneg _)
  have H (i) (l : i ∈ I) : ContinuousOn (G i) (sphere c R) :=
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      (fun z Z ↦ sub_ne_zero.mpr (dist_pos.mp (S i l z Z).1))).smul
      ((h i l).continuousOn.mono sphere_subset_closedBall)
  have T (i) (l : i ∈ I) : circleAverage (G i) c R = F i (u i) :=
    ((h i l).differentiableOn.diffContOnCl_ball
      (show closedBall c |R| ⊆ closedBall c R by rw [abs_of_pos p])).circleAverage_smul_div
      (mem_ball.mpr (by rw [abs_of_pos p];linarith only [p,d i l]))
  have U : ∀ i ∈ I, CircleIntegrable (fun z ↦ ‖G i z‖) c R :=
    fun i l ↦ (H i l).norm.circleIntegrable p.le
  calc
    _ ≤ ∑ i ∈ I, circleAverage (fun z ↦ ‖G i z‖) c R :=
      Finset.sum_le_sum fun i l ↦ (congrArg norm (T i l)).ge.trans
        Real.norm_circleAverage_le_circleAverage_norm
    _ = circleAverage (fun z ↦ ∑ i ∈ I, ‖G i z‖) c R :=
      (Real.circleAverage_fun_sum U).symm
    _ ≤ 2*A := by
      apply Real.circleAverage_mono_on_of_le_circle
      · have V : (fun z ↦ ∑ i ∈ I, ‖G i z‖) = ∑ i ∈ I, fun z ↦ ‖G i z‖ := by
          funext z
          simp only [Finset.sum_apply]
        rw [V]
        exact CircleIntegrable.sum I U
      intro z Z
      rw [abs_of_pos p] at Z
      apply le_trans _ (mul_le_mul_of_nonneg_left (b z Z) (by norm_num : (0:ℝ) ≤ 2))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i l ↦ (S i l _ Z).2

end
end MandelbrotArea.Periods.Surgery.RootFloor
