module

public import MandelbrotArea.SurgeryRootFloorPairedSums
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
# The inverse mass forced between two visits with separated derivatives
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

public lemma segment_mass (c : ℂ) (l : i ≤ j) :
    ‖partialSum c (j+1)-partialSum c (i+1)‖ ≤ weights c j - weights c i := by
  have X := Nat.succ_le_succ l
  rw [partialSum,partialSum,weights,weights,Finset.sum_range_sub_sum_range X,
    Finset.sum_range_sub_sum_range X]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_inv _)

/-- If a late partial sum is significant and two nearby visits have
different dynamical derivatives, the interval between them must
account for a definite share of the inverse mass. -/
public theorem separation (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (v : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ →
      η*weights c k ≤ ‖partialSum c (j+1)‖ →
      ε ≤ ‖dyn c (j+1)-dyn c (i+1)‖ →
      ε*η/2*weights c k ≤ ‖dyn c (i+1)‖*(weights c j-weights c i) := by
  obtain ⟨δ,d,F⟩ := paired_sums s f b t (show 0 < ε*η/2 by positivity)
  refine ⟨δ,d,?_⟩
  intro k i j h l z x y P Q
  have Z := F h l z x y
  let u := dyn c (j+1)*partialSum c (j+1)-dyn c (i+1)*partialSum c (i+1)
  let w := dyn c (i+1)*(partialSum c (j+1)-partialSum c (i+1))
  have U : ε*(η*weights c k) ≤ ‖u-w‖ := by
    rw [show u-w=(dyn c (j+1)-dyn c (i+1))*partialSum c (j+1) by unfold u w;ring,norm_mul]
    exact mul_le_mul Q P (mul_pos v (weights_pos _ _)).le (norm_nonneg _)
  have W : ‖w‖ ≤ ‖dyn c (i+1)‖*(weights c j-weights c i) := by
    rw [show w=dyn c (i+1)*(partialSum c (j+1)-partialSum c (i+1)) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (segment_mass c l.le) (norm_nonneg _)
  have M := (U.trans (norm_sub_le u w)).trans (add_le_add Z W)
  linarith only [M]

end
end MandelbrotArea.Periods.Surgery.RootFloor
