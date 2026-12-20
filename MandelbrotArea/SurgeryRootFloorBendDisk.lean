module

public import MandelbrotArea.SurgeryRootFloorFamily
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
# A bound for spatial derivatives over a parameter disk
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

/-- A uniform bound on the sum of the absolute spatial derivatives
also holds as the parameter moves. -/
public theorem bend_disk :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting →
      Clear c n r → ∀ a ∈ closedBall c (r^2/(K*weights c n)), ∀ i ≤ n,
        dyn a i ≠ 0 ∧ (∑ j ∈ Finset.range (i+1), ‖bend a j‖) ≤ K*weights c n/r^2 := by
  obtain ⟨A,u,H⟩ := polydisk
  refine ⟨32*A,by linarith only [u],?_⟩
  intro c n r s h a I i l
  have P := sq_pos_of_pos h.pos
  have V := one_pos.trans_le u
  have T := weights_pos c n
  obtain ⟨b,M,G⟩ := H s h
  rw [mem_closedBall,le_div_iff₀ (by positivity : 0 < 32*A*weights c n),dist_comm] at I
  have D : A*weights c n*dist c a ≤ r^2 := by linarith only [I,P]
  have X : dist a c ≤ r^2/16 := by
    rw [dist_comm]
    have m := one_le_mul_of_one_le_of_one_le u (weights_one c n)
    linarith only [I,P,mul_le_mul_of_nonneg_right m (dist_nonneg (x:=c) (y:=a))]
  constructor
  · have F := (G i l).2 a a D (by linarith only [X,P])
    rw [(state a a i).2.deriv] at F
    exact norm_pos_iff.mp (pos_of_mul_pos_right (one_pos.trans F) (G i l).1.le)
  have Y := Finset.sum_le_sum_of_subset_of_nonneg (f:=b)
    (Finset.range_mono (Nat.succ_le_succ l)) (fun j J _ ↦
      (G j (Nat.le_of_lt_succ (Finset.mem_range.mp J))).1.le)
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), 2*b j/(r^2/16) := by
      apply Finset.sum_le_sum
      intro j J
      obtain ⟨p,Z⟩ := G _ ((Nat.le_of_lt_succ (Finset.mem_range.mp J)).trans l)
      apply bend_bound (by positivity) p
      intro y W
      exact Z a y D (by linarith only [dist_triangle y a c,X,mem_ball.mp W])
    _ = 32*(∑ j ∈ Finset.range (i+1), b j)/r^2 := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Y.trans M) (by norm_num : (0:ℝ) ≤ 32)).trans_eq
        (by ring)) P.le

end
end MandelbrotArea.Periods.Surgery.RootFloor
