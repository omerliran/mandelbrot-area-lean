module

public import MandelbrotArea.SurgeryRootFloorLogarithm
public import MandelbrotArea.TileGrowthUncountable
public import MandelbrotArea.RimReturnPlaneSeparatorMass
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
# Precritical points force quantitatively small critical values
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
open Renorm.Envelope.DiameterGrowth

/-- A precritical point forces a return with a bound linear in its
distance to the critical value. The derivative sum is taken only
through the cutoff. -/
public theorem precritical_small (s : c ∉ attracting) (e : z ∈ zeros c n) :
    ∃ i ≤ n, ‖critical i c‖ ≤ 2 * mass c (n+1) * dist z c := by
  obtain ⟨j,l,h⟩ := e
  have p : 0 < dist z c := dist_pos.mpr fun w ↦ by
    rw [w,← critical_eq] at h
    exact LocalSize.no_zero s j h
  have m : 0 < mass c (n+1) := by
    apply lt_of_lt_of_le _ (mass_mono c (show 1 ≤ n+1 by omega))
    simp [FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.mass,dyn,orbit]
  have t := Real.sqrt_pos_of_pos p
  obtain ⟨i,I,u⟩ := root_forces (mul_pos t m) (le_refl 1) t
    (by rw [one_mul,Real.sq_sqrt p.le]) h
    (mul_le_mul_of_nonneg_left (mass_mono c (Nat.add_le_add_right l 1)) t.le)
  refine ⟨i,I.trans l,u.trans_eq ?_⟩
  rw [show 2*1*(√(dist z c)*mass c (n+1))*√(dist z c) =
    2*mass c (n+1)*(√(dist z c))^2 by ring,Real.sq_sqrt p.le]

public theorem precritical_floor (s : c ∉ attracting) (e : z ∈ zeros c n)
    (h : ∀ i ≤ n, ‖dyn c i‖ ≤ B) :
    1 ≤ 4*((n:ℝ)+2)^3 * mass c (n+1) * B * dist z c := by
  obtain ⟨i,I,t⟩ := precritical_small s e
  have q : NoShort c (i+1) := fun _ _ m ↦ s (mem_iUnion.mpr ⟨_,m⟩)
  have D := cubic q
  rw [Rescaling.critical_step,Nat.cast_add,Nat.cast_one] at D
  have b := (norm_nonneg _).trans (h _ I)
  have v := (show (i:ℝ) ≤ n by exact_mod_cast I)
  refine D.trans ?_
  calc
    _ ≤ ((n:ℝ)+2)^3 * (2 * (2*mass c (n+1)*dist z c) * B) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [v]) _)
        _ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num)) (h _ I)
        (norm_nonneg _) (by linarith only [(norm_nonneg _).trans t])
    _ = _ := by ring

end
end MandelbrotArea.Periods.Surgery.RootFloor
