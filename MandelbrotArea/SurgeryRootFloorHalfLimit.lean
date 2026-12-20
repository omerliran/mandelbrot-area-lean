module

public import MandelbrotArea.SurgeryRootFloorVariation
public import MandelbrotArea.RimReturnPlaneOmit
public import MandelbrotArea.RescaleLocal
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
# A uniform image bound before any precritical landing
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

open Renorm.Expansion Renorm.Julia Renorm.Contraction
variable {u v b t : ℝ} {h q l : ℕ}

/-- A single bound for all terminal iterates of disks containing
no earlier zero. The bound holds on the concentric half disk. -/
public theorem half_limit :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {m : ℕ} {R : ℝ}, c ∈ exceptional → 2 ≤ m →
      0 < R → (∀ i < m, ∀ z, (quad c)^[i] z = 0 → R ≤ dist z c) →
      ∀ z ∈ ball c (R/2), ‖(quad c)^[m] z‖ < B := by
  let C := |Punctures.cost 2 8| * 2
  refine ⟨C^2+3,by linarith only [sq_nonneg C],?_⟩
  intro c m R s u p g z b
  have j : 0 < m-1 := by omega
  have v : ‖c‖ ≤ 2 := critical_bound s.1 0
  have w (y) (d : y ∈ ball c (2*(R/2))) :
      (quad c)^[m-1] y ≠ 0 ∧ (quad c)^[m-1] y ≠ c := by
    have q : dist y c < R := by linarith only [mem_ball.mp d]
    refine ⟨fun e ↦ q.not_ge (g _ (by omega) y e),?_⟩
    intro e
    rw [show m-1 = (m-2)+1 by omega,iterate_succ_apply',quad] at e
    have h := add_eq_right.mp e
    exact q.not_ge (g (m-2) (by omega) y (by
      by_contra a
      exact pow_ne_zero 2 a h))
  have a : (0:ℂ) ≠ c := (show c ≠ 0 from LocalSize.no_zero s.2 0).symm
  have d := FlightPressure.Chart.Plane.two (half_pos p) a
    ((iterate_entire c (m-1)).mono (subset_univ _)) w
    (mem_closedBall_self (half_pos p).le) (ball_subset_closedBall b)
    (by norm_num : (1:ℝ) ≤ 8) (by
      rw [sub_zero,sub_zero,← critical_eq]
      linarith only [critical_bound s.1 (m-1),outside_small s.2])
  rw [sub_zero,sub_zero] at d
  have h : ‖(quad c)^[m-1] z‖ ≤ C := d.trans
    (mul_le_mul (le_abs_self _) v (norm_nonneg _) (abs_nonneg _))
  rw [show m = m-1+1 by omega,iterate_succ_apply',quad]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,v]

end
end MandelbrotArea.Periods.Surgery.RootFloor
