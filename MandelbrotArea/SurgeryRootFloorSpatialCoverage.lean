module

public import MandelbrotArea.SurgeryRootFloorEarlierRoot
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
# A dynamical coverage test allowing decay of the terminal sum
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


/-- A test involving only the dynamical plane. The threshold is
universal and the signed sum is allowed to be a vanishing fraction
of the mass. -/
public theorem spatial_coverage :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {A : ℝ}, c ∈ exceptional → 0 < A →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1),
        K*dist y c < (‖partialSum c (n+1)‖/weights c n)^2*dist z c) → Ample c := by
  obtain ⟨L,t,H⟩ := earlier_root
  refine ⟨2*L,by linarith only [t],?_⟩
  intro c A s a h
  apply LastDisk.coverage s a one_pos
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨e,y,Y,V⟩,j⟩
  refine ⟨e,?_⟩
  obtain ⟨z,Z,u⟩ := H s.2 j Y
  by_contra! l
  exact (V z Z).not_ge (u.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left l.le (zero_le_one.trans t)]) dist_nonneg))

public theorem spatial_limit (s : InfiniteReturns c) (f : ¬Ample c)
    (a : 0 < A) (e : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      (∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1), K*dist y c < dist z c) →
      ‖partialSum c (n+1)‖ < η*weights c n := by
  obtain ⟨L,t,H⟩ := spatial_coverage
  refine ⟨max 1 (L/η^2),le_max_left ..,?_⟩
  by_contra X
  apply f
  apply H s.exceptional_mem a
  apply (not_eventually.mp X).mono
  intro n u
  push Not at u
  obtain ⟨Y,⟨y,U,V⟩,J⟩ := u
  refine ⟨Y,y,U,?_⟩
  intro z Z
  have B := (mul_le_mul_of_nonneg_right (le_max_right 1 (L/η^2))
    (dist_nonneg (x:=y) (y:=c))).trans_lt (V z Z)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos e),mul_comm (dist z c)] at B
  exact B.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ e.le ((le_div_iff₀ (weights_pos c n)).mpr J) 2) dist_nonneg)

end
end MandelbrotArea.Periods.Surgery.RootFloor
