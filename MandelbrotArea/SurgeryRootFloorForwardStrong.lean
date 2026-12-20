module

public import MandelbrotArea.SurgeryRootFloorForwardCoverage
public import MandelbrotArea.RimReturnGapSubperiodBound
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
# A uniformly strong visit in every initial fraction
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

open Ramified.Landing.FullPull.Gap

/-- One universal derivative floor works for all time fractions
and all caps on the derivative at the end. -/
public theorem forward_strong :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : ℕ) {K : ℝ}, 1 ≤ K →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ∀ t : ℕ, n+1 ≤ b*t →
          ∃ i < t, ‖critical i c‖ ≤ C*‖critical n c‖ ∧ δ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨L,ε,l,q,H⟩ := Subperiod.retained
  refine ⟨ε,q,?_⟩
  intro b K k
  obtain ⟨T,u,G⟩ := forward_failure b k
  refine ⟨L*T,one_le_mul_of_one_le_of_one_le l u,?_⟩
  intro c s f
  filter_upwards [G s f] with n g e t p
  have a := norm_pos_iff.mpr (LocalSize.no_zero s n)
  rw [mul_assoc]
  exact H s (by positivity) (g e t p)

/-- Failure forces an early dynamical derivative comparable
from below to the inverse radius, even for unshielded visits. -/
public theorem forward_growth (b : ℕ) (k : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K → ∀ t : ℕ, n+1 ≤ b*t →
        ∃ i < t, 1 ≤ C*‖critical n c‖*‖dyn c i‖ := by
  obtain ⟨ε,q,H⟩ := forward_strong
  obtain ⟨T,u,G⟩ := H b k
  refine ⟨2*T/ε,by positivity,?_⟩
  intro c s f
  filter_upwards [G s f] with n g e t p
  obtain ⟨i,j,r,w⟩ := g e t p
  refine ⟨i,j,?_⟩
  rw [critical_step] at w
  field_simp
  linarith only [w,mul_le_mul_of_nonneg_right r (norm_nonneg (dyn c i))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
