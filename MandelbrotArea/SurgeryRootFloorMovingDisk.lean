module

public import MandelbrotArea.SurgeryRootFloorSublevelBound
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
# Uniform control of the displacement of a moving preimage
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


/-- Every sufficiently close terminal root moves throughout a
parameter disk with a bound on the full displacement. -/
public theorem moving_disk :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting → Clear c n r →
      (quad c)^[n] y = 0 → dist y c ≤ r^2/256 →
      let R := r^2/(K*weights c n)
      Schottky.clear c R n ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c R) ∧
        F c = c-y ∧ ‖deriv F c-partialSum c (n+1)‖ ≤ K*weights c n/r^2*dist y c ∧
        ∀ a ∈ ball c R, ‖F a‖ < r^2/64 ∧ (F a = 0 → critical n a = 0) := by
  obtain ⟨A,t,H⟩ := moving_error
  have u : 1 ≤ A := by linarith only [t]
  have p := one_pos.trans_le u
  refine ⟨256*A,by linarith only [t],?_⟩
  intro c y n r s h e b R
  have w := weights_pos c n
  have P := sq_pos_of_pos h.pos
  have U : 0 < dist y c := dist_pos.mpr fun z ↦ by
    rw [z,← critical_eq] at e
    exact LocalSize.no_zero s n e
  let S := r^2/(A*weights c n)
  have q : 0 < S := div_pos P (mul_pos p w)
  have L : R = S/256 := by unfold R S; rw [div_div]; ring
  have D : R ≤ S := by linarith only [L,q]
  have R₀ : 0 < R := by linarith only [L,q]
  have Z : A*weights c n*R = r^2/256 := by
    rw [L,← mul_div_assoc]
    unfold S
    rw [mul_div_cancel₀ _ (mul_pos p w).ne']
  obtain ⟨C,J⟩ := H s h
  obtain ⟨f,Y,I⟩ := Schottky.moving C le_rfl e q
  let F := id-f
  have F₀ : F c = c-y := by simp [F,I]
  have N : AnalyticOnNhd ℂ F (ball c R) :=
    (analyticOnNhd_id.sub Y.ana).mono (ball_subset_ball D)
  refine ⟨fun _ a ↦ C _ (ball_subset_ball D a),F,N,F₀,?_,?_⟩
  · have M := J Y (mem_ball_self q) (T:=2*dist y c)
      (by rw [I]; linarith only [U]) (by linarith only [b,P])
    rw [dist_self,mul_zero,add_zero] at M
    apply M.trans
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ P.le
    linarith only [mul_pos (mul_pos p w) U]
  have G (a) (m : a ∈ ball c R) (d : ‖F a‖ ≤ r^2/64) :
      ‖deriv F a‖ ≤ A*weights c n := by
    have X : dist (f a) a < r^2/32 := by
      rw [dist_comm,dist_eq_norm a (f a)]
      change ‖F a‖ < _
      linarith only [d,P]
    have B := J Y (ball_subset_ball D m) X le_rfl
    have V : weights c n*dist a c ≤ r^2/256 := by
      rw [← Z,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mem_ball.mp m).le w.le).trans
        (le_mul_of_one_le_left (mul_pos w R₀).le u)
    have T : ‖deriv F a-partialSum c (n+1)‖ ≤ A*weights c n/2 := by
      apply B.trans
      rw [div_mul_eq_mul_div,div_le_iff₀ P]
      linarith only [mul_le_mul_of_nonneg_left V (mul_pos p w).le,mul_pos (mul_pos p w) P]
    have M : ‖partialSum c (n+1)‖ ≤ weights c n := partialSum_le le_rfl
    linarith only [T,M,norm_sub_norm_le (deriv F a) (partialSum c (n+1)),
      mul_le_mul_of_nonneg_right t w.le,w]
  have B : ‖F c‖+A*weights c n*R ≤ r^2/64 := by
    rw [F₀,← dist_eq_norm,dist_comm,Z]
    linarith only [b,P]
  intro a m
  refine ⟨sublevel_bound N (mul_pos p w) R₀ B G a m,?_⟩
  intro X
  have V := Y.ends a (ball_subset_ball D m)
  rwa [← sub_eq_zero.mp (show a-f a = 0 from X),← critical_eq] at V

end
end MandelbrotArea.Periods.Surgery.RootFloor
