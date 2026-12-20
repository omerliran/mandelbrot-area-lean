module

public import MandelbrotArea.SurgeryRootFloorRecordDrop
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
# A power bound at a weighted derivative record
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


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open QuadTransfer.Bands.Test.Prefix

/-- The derivative floor turns a weighted record into the power
bound used for terminal packing. -/
public lemma record_slope (s : c ∉ attracting) (r : WeightedLow c K (n+1))
    (d : Contacts.Deep c n 1) (p : 0 < B) (b : 1 ≤ B*‖dyn c (n+1)‖) :
    VariableDisk.Slope c n (B*K) 2 := by
  intro i l
  have f := r (i+1) (Nat.succ_le_succ l.le)
  have a : ‖critical n c‖ ≤ ‖critical i c‖ := by simpa using d _ l
  rw [square_distance,square_distance,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) a 2)] at f
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have Q := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have w := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
  rw [two_mul,Real.exp_add,← sq,stretch,Real.exp_log (div_pos Q P),
    div_pow,← mul_div_assoc,← one_div,div_le_div_iff₀ w (sq_pos_of_pos P)]
  linarith only [mul_le_mul_of_nonneg_left f p.le,mul_le_mul_of_nonneg_left b (sq_nonneg ‖critical n c‖)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
