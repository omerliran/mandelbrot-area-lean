module

public import MandelbrotArea.SurgeryRootFloorLogarithm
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
# Relative derivative control across a single inverse step
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

/-- In a sufficiently short inverse step, both the cost and the
relative loss in the derivative are controlled. -/
public theorem short_step (p : 0 < R) (t : 0 < B)
    (h : ∀ z ∈ ball c (R/2), 1 < B * ‖deriv ((quad c)^[n]) z‖)
    (v : dist x c ≤ R/4) (e : dist ((quad c)^[n] x) y = d)
    (u : 48*d/R*B ≤ 1/2) :
    ∃ w, (quad c)^[n] w = y ∧ dist w x ≤ 2*B*d ∧
      (1-48*d/R*B)*‖deriv ((quad c)^[n]) w‖ ≤ ‖deriv ((quad c)^[n]) x‖ := by
  rcases (show 0 ≤ d from e ▸ dist_nonneg).eq_or_lt with a|a
  · subst d
    rw [← a]
    exact ⟨x,eq_of_dist_eq_zero a.symm,by simp,by simp⟩
  let F := (quad c)^[n]
  let g := (deriv F)⁻¹
  have I (z) (Z : z ∈ ball c (R/2)) : 0 < ‖deriv F z‖ ∧ ‖g z‖ < B := by
    have b : 1 < B * ‖deriv F z‖ := h _ Z
    have q := pos_of_mul_pos_right (one_pos.trans b) t.le
    exact ⟨q,by simp only [g,Pi.inv_apply,norm_inv];rw [← one_div];exact (div_lt_iff₀ q).mpr b⟩
  have X : x ∈ ball c (R/2) := mem_ball.mpr (by linarith only [p,v])
  have G := I _ X
  have P : 0 < ‖g x‖ := by
    simp only [g,Pi.inv_apply,norm_inv]
    exact inv_pos.mpr G.1
  let T := 3*‖g x‖*d
  have Y : T ≤ R/2/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p] at u
    unfold T
    linarith only [mul_le_mul_of_nonneg_right G.2.le a.le,u,p]
  have M : ball x (R/2/2) ⊆ ball c (R/2) :=
    ball_subset_ball' (by linarith only [v])
  have V : AnalyticOnNhd ℂ g (ball x (R/2/2)) :=
    ((iterate_entire c n).deriv.mono (subset_univ _)).inv
      (fun z Z ↦ norm_pos_iff.mp (I _ (M Z)).1)
  have J (z) (Z : z ∈ ball x T) : 0 < ‖deriv F z‖ ∧
      ‖g z-g x‖ < 48*d/R*B*‖g x‖ := by
    refine ⟨(I _ (M (ball_subset_ball (by linarith only [Y,p]) Z))).1,?_⟩
    apply (local_variation (half_pos p) V (fun _ z ↦ (I _ (M z)).2) Y Z).trans_eq
    unfold T
    ring
  have H : ∀ z ∈ ball x T, 1 < 2*‖g x‖ * ‖deriv F z‖ := by
    intro z Z
    have b : ‖g z‖ < 2*‖g x‖ := by
      linarith only [norm_sub_norm_le (g z) (g x),(J z Z).2,
        mul_le_mul_of_nonneg_right u P.le,P]
    apply (div_lt_iff₀ (J z Z).1).mp
    rw [one_div,← norm_inv]
    exact b
  obtain ⟨w,W,D⟩ := advance (by positivity : 0 < 2*‖g x‖) H
    (y:=y) (x:=x) (by rw [dist_self,zero_add,e];unfold T;linarith only [mul_pos P a])
  rw [dist_self,zero_add,e] at D
  refine ⟨w,W,D.trans (by gcongr; exact G.2.le),?_⟩
  have Z : w ∈ ball x T := mem_ball.mpr
    (by unfold T;linarith only [D,mul_pos P a])
  obtain ⟨j,Q⟩ := J _ Z
  have S : (1-48*d/R*B)*‖g x‖ ≤ ‖g w‖ := by
    rw [norm_sub_rev] at Q
    linarith only [norm_sub_norm_le (g x) (g w),Q]
  simp only [g,Pi.inv_apply,norm_inv,← div_eq_mul_inv] at S
  rw [div_le_iff₀ G.1,inv_mul_eq_div,le_div_iff₀ j] at S
  exact S

end
end MandelbrotArea.Periods.Surgery.RootFloor
