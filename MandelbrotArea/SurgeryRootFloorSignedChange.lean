module

public import MandelbrotArea.SurgeryRootFloorBendDisk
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
# Persistence of complex cancellation in a parameter disk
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

/-- Persistence of cancellation. The variation bound is proportional
to the largest *complex partial sum* at the original parameter. -/
public theorem signed_change :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {r S : ℝ}, c ∉ attracting →
      Clear c n r → (∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ S) →
      ∀ a ∈ closedBall c (r^2/(K*weights c n)), ∀ i ≤ n,
        ‖partialSum a (i+1)-partialSum c (i+1)‖ ≤ K*weights c n/r^2*S*dist a c := by
  obtain ⟨A,u,H⟩ := bend_disk
  refine ⟨6*A,by linarith only [u],?_⟩
  intro c n r S s h m
  have P := sq_pos_of_pos h.pos
  have V := one_pos.trans_le u
  have T := weights_pos c n
  let L := 3*(A*weights c n/r^2)
  let R := r^2/(6*A*weights c n)
  have U : 2*L*R ≤ 1 := by
    have t := h.pos
    unfold R L
    field_simp
    norm_num
  have F (a) (d : a ∈ closedBall c R) (i) (l : i ≤ n) :
      DifferentiableAt ℂ (fun z ↦ partialSum z (i+1)) a ∧
      ∀ B, (∀ j ≤ n, ‖partialSum a (j+1)‖ ≤ B) →
        ‖deriv (fun z ↦ partialSum z (i+1)) a‖ ≤ L*B := by
    have q : R ≤ r^2/(A*weights c n) := by
      unfold R
      exact div_le_div_of_nonneg_left P.le (by positivity)
        (by linarith only [mul_pos V T])
    obtain ⟨e,f⟩ := H s h a (closedBall_subset_closedBall q d) i l
    refine ⟨(partial_motion e).differentiableAt,?_⟩
    intro B g
    have o := (norm_nonneg _).trans (g i l)
    rw [(partial_motion e).deriv]
    exact (swing_bound (n:=i) (fun j J ↦ g j (J.trans l))).trans
      ((mul_le_mul_of_nonneg_left f (show 0 ≤ 3*B by positivity)).trans_eq
        (by unfold L;ring))
  have Q := family_change (f:=fun i z ↦ partialSum z (i+1))
    (show 0 ≤ R by unfold R;positivity) (by unfold L;positivity) U m F
  intro a d i l
  exact (Q a d i l).trans_eq (by unfold L;ring)

end
end MandelbrotArea.Periods.Surgery.RootFloor
