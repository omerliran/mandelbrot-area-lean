module

public import MandelbrotArea.SurgeryRootFloorResume
public import MandelbrotArea.SurgeryRootFloorMassWindow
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
# A terminal linear approximation from precritical clearance
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

/-- On a larger precritical-free scale the lift at the final index
is controlled by the final partial sum, with arbitrarily small
error relative to the absolute mass. -/
public theorem final_linear (e : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {m : ℕ} {r : ℝ}, c ∉ attracting →
      Clear c m r → 0 < dist c a → C*weights c m*dist c a ≤ r^2 →
      ∃ x, (quad c)^[m] x = critical m a ∧
        ‖x-c-partialSum c (m+1)*(a-c)‖ ≤ ε*weights c m*dist c a := by
  obtain ⟨K,t,H⟩ := two_bounds
  have p := one_pos.trans_le t
  let T := Real.log (1+ε/(4*K))
  have u : 0 < T := Real.log_pos (by linarith only [show 0 < ε/(4*K) by positivity])
  let C := max (16*K/T) (16*K*Real.exp T)
  have y : 1 ≤ C :=
    (one_le_mul_of_one_le_of_one_le (show 1 ≤ 16*K by linarith only [t])
      (Real.one_le_exp_iff.mpr u.le)).trans (le_max_right ..)
  refine ⟨C,y,?_⟩
  intro c a m r s Q d v
  have w := weights_pos c m
  have R := sq_pos_of_pos Q.pos
  have M (i) (l : i ≤ m) : ‖partialSum c (i+1)‖ ≤ weights c m :=
    partialSum_le (Nat.succ_le_succ l)
  obtain ⟨b,g,J⟩ := H s Q M
  have L : 16*dist c a/r^2*(∑ i ∈ Finset.range (m+1), b i) ≤ T := by
    rw [div_mul_eq_mul_div,div_le_iff₀ R]
    have G := ((div_le_iff₀ u).mp (show 16*K/T ≤ C from le_max_left ..))
    linarith only [mul_le_mul_of_nonneg_left g d.le,
      mul_le_mul_of_nonneg_right G (mul_pos w d).le,mul_le_mul_of_nonneg_left v u.le]
  have Z : 4*(K*weights c m*dist c a)*Real.exp
      (16*dist c a/r^2*(∑ i ∈ Finset.range (m+1), b i)) ≤
      4*(K*weights c m*dist c a)*Real.exp T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr L) (by positivity)
  have D : 4*(K*weights c m*dist c a)*Real.exp T ≤ r^2/4 := by
    linarith only [v,mul_le_mul_of_nonneg_right (show 16*K*Real.exp T ≤ C from le_max_right ..)
      (mul_pos w d).le]
  obtain ⟨x,U,F⟩ := accumulated R (mul_pos p w) d
    (fun i l ↦ (M _ l).trans (le_mul_of_one_le_left w.le t)) J (Z.trans D)
  refine ⟨x,U,?_⟩
  have E : 4*(K*weights c m*dist c a)*Real.exp T =
      4*(K*weights c m*dist c a)+ε*weights c m*dist c a := by
    unfold T
    rw [Real.exp_log (by positivity)]
    field_simp
  linarith only [F.trans Z,E]

end
end MandelbrotArea.Periods.Surgery.RootFloor
