module

public import MandelbrotArea.SurgeryRootFloorMatchedRatios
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
# Absolute and complex mass of matched segments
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

public lemma tail_sum (c : ℂ) (i h : ℕ) :
    (∑ a ∈ Finset.range h, dyn c (i+1) / dyn c (a+(i+1))) =
      dyn c (i+1)*(partialSum c (h+i+1)-partialSum c (i+1)) := by
  unfold partialSum
  rw [show h+i+1=i+1+h by omega,Finset.sum_range_add,add_sub_cancel_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.add_comm (i+1),div_eq_mul_inv]

public lemma tail_norm (c : ℂ) (i h : ℕ) :
    (∑ a ∈ Finset.range h, ‖dyn c (i+1) / dyn c (a+(i+1))‖) =
      ‖dyn c (i+1)‖*(weights c (h+i)-weights c i) := by
  unfold weights
  rw [show h+i+1=i+1+h by omega,Finset.sum_range_add,add_sub_cancel_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.add_comm (i+1),norm_div,div_eq_mul_inv]

public lemma tail_error {f g : ℕ → ℂ}
    (a : ∀ j < h, ‖f j-g j‖ ≤ ε*‖g j‖) :
    ‖(∑ j ∈ Finset.range h, f j)-(∑ j ∈ Finset.range h, g j)‖ ≤
      ε*∑ j ∈ Finset.range h, ‖g j‖ ∧
    |(∑ j ∈ Finset.range h, ‖f j‖)-(∑ j ∈ Finset.range h, ‖g j‖)| ≤
      ε*∑ j ∈ Finset.range h, ‖g j‖ := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  have b : (∑ j ∈ Finset.range h, ‖f j-g j‖) ≤ ∑ j ∈ Finset.range h, ε*‖g j‖ :=
    Finset.sum_le_sum fun j l ↦ a j (Finset.mem_range.mp l)
  refine ⟨(norm_sum_le _ _).trans b,?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ abs_norm_sub_norm_le (f j) (g j)).trans b)

end
end MandelbrotArea.Periods.Surgery.RootFloor
