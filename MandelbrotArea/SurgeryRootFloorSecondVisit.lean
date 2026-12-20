module

public import MandelbrotArea.SurgeryRootFloorLiftVisit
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
# Two visits and a short precritical point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

/-- A landing close to zero supplies a nearby preimage with depth
at most the flight time, regardless of the intervening orbit. -/
public theorem second_visit (s : c ∉ attracting) (p : 0 < r)
    (a : ‖(quad c)^[m] x‖ ≤ r) :
    ∃ z ∈ zeros c m, dist z c ≤ max (9*dist x c) (scaleCost*(3*r)^2) := by
  by_cases h : ∀ i ≤ m, 3*r ≤ ‖critical i c‖
  · obtain ⟨z,e,l⟩ := (lift_visit p a h).1
    exact ⟨z,⟨m,le_rfl,e⟩,l.trans (le_max_left ..)⟩
  push Not at h
  obtain ⟨i,l,b⟩ := h
  obtain ⟨z,⟨j,k,Z⟩,d⟩ := first_root s i
  exact ⟨z,⟨j,k.trans l,Z⟩,(d.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) b.le 2) (zero_le_one.trans scale_one))).trans
      (le_max_right ..)⟩

/-- Two visits in a disk give a preimage at the squared scale whose
depth is strictly less than their time separation. -/
public theorem between_visits (s : c ∉ attracting) (u : i < j)
    (a : ‖critical i c‖ ≤ r) (b : ‖critical j c‖ ≤ r) :
    ∃ z ∈ zeros c (j-i-1), dist z c ≤ 9*scaleCost*r^2 := by
  have p := (norm_pos_iff.mpr (LocalSize.no_zero s j)).trans_le b
  have g : (quad c)^[j-i-1] (critical (i+1) c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,show j-i-1+(i+1) = j by omega,critical_eq]
  obtain ⟨z,Z,d⟩ := second_visit s p (x:=critical (i+1) c) (m:=j-i-1) (by rwa [g])
  have v : dist (critical (i+1) c) c = ‖critical i c‖^2 := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
      ← critical_eq]
  refine ⟨z,Z,d.trans (max_le ?_ ?_)⟩
  · rw [v]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) a 2,
      mul_le_mul_of_nonneg_right scale_one (sq_nonneg r)]
  exact le_of_eq (by ring)

end
end MandelbrotArea.Periods.Surgery.RootFloor
