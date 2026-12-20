module

public import MandelbrotArea.SurgeryRootFloorPairedDerivatives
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
# A coverage test using only the critical orbit and its dynamical derivatives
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

public lemma reaction (s : dyn c i ≠ 0) :
    deriv (critical (i+1)) c = dyn c (i+1)*partialSum c (i+1)+1 := by
  rw [param_succ,partialSum,← ratio_up_to s,dyn_succ]
  field_simp

/-- This uses unperturbed orbit data only. -/
public theorem paired_sums (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ →
      ‖dyn c (j+1)*partialSum c (j+1)-dyn c (i+1)*partialSum c (i+1)‖ ≤
        ε * weights c k := by
  obtain ⟨δ,d,H⟩ := paired_derivatives s f b t 1 e
  refine ⟨δ,d,?_⟩
  intro k i j h l z x y
  have M := H h l z x y
  simp only [pow_one,iteratedDeriv_one,reaction (s.nonzero _),add_sub_add_right_eq_sub] at M
  rw [mul_comm ε, mul_assoc] at M
  exact le_of_mul_le_mul_left M (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k)))

public theorem response_coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε)
    (w : ∀ δ : ℝ, 0 < δ → ∃ k i j, Shielded c k B ∧ i < j ∧ j ≤ k ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧
      dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ ∧
      ε*weights c k <
        ‖dyn c (j+1)*partialSum c (j+1)-dyn c (i+1)*partialSum c (i+1)‖) :
    Ample c := by
  by_contra f
  obtain ⟨δ,d,H⟩ := paired_sums s f b t e
  obtain ⟨k,i,j,h,l,z,x,y,g⟩ := w δ d
  exact g.not_ge (H h l z x y)

end
end MandelbrotArea.Periods.Surgery.RootFloor
