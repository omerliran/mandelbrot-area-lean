module

public import MandelbrotArea.SurgeryRootFloorRetain
public import MandelbrotArea.TransportCost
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
# Two controls for the error in a linear displacement
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {g X Y : ℂ} {E T : ℝ} {F : ℂ → ℂ}

public lemma local_variation (p : 0 < R) (a : AnalyticOnNhd ℂ F (ball c (R/2)))
    (m : ∀ z ∈ ball c (R/2), ‖F z‖ < B) (d : T ≤ R/4) (X : x ∈ ball c T) :
    ‖F x-F c‖ < (8*B/R)*T := by
  have b : 0 < B := (norm_nonneg _).trans_lt (m _ (mem_ball_self (half_pos p)))
  have J (z) (Z : z ∈ ball c T) : ball z (R/4) ⊆ ball c (R/2) :=
    ball_subset_ball' (by linarith only [d,mem_ball.mp Z])
  have M (z) (Z : z ∈ ball c T) : ‖deriv F z‖ ≤ 8*B/R := by
    have U : MapsTo F (ball z (R/4)) (closedBall (F z) (2*B)) := by
      intro y Y
      refine mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans ?_)
      linarith only [m y (J z Z Y),m z (J z Z (mem_ball_self (by positivity)))]
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball (a.differentiableOn.mono (J z Z))
      U (by positivity : 0 < R/4)).trans_eq (by ring)
  have g : ball c T ⊆ ball c (R/2) := ball_subset_ball (by linarith only [d,p])
  have v := dist_nonneg.trans_lt (mem_ball.mp X)
  have L := (convex_ball c T).norm_image_sub_le_of_norm_deriv_le
    (fun z Z ↦ (a z (g Z)).differentiableAt) M (mem_ball_self v) X
  rw [← dist_eq_norm x c] at L
  exact L.trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp X) (by positivity))

open ReturnJet.Reciprocal.Translation

public lemma partial_piece (s : ∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ A)
    (l : j ≤ n) : ‖(dyn c j)⁻¹‖ ≤ 2*A := by
  have t := s _ l
  cases j with
  | zero =>
    have o : 1 ≤ A := by simpa [partialSum,dyn,orbit] using t
    simpa only [show dyn c 0 = 1 from rfl,inv_one,norm_one] using (show 1 ≤ 2*A by linarith)
  | succ j =>
    rw [partialSum_step] at t
    have u := norm_sub_le (partialSum c (j+1)+(dyn c (j+1))⁻¹) (partialSum c (j+1))
    rw [add_sub_cancel_left] at u
    linarith only [t,u,s _ (Nat.le_of_succ_le l)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
