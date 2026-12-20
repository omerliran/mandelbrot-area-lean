module

public import MandelbrotArea.SurgeryRootFloorFraction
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
# No derivative record or shielding needed at any fixed fraction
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

public theorem fraction_coverage (b : ℕ) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ ∃ t : ℕ, n+1 ≤ b*t ∧
        ∀ j < t, ∀ z, (quad c)^[j] z = 0 → C*‖critical n c‖^2 < dist z c) → Ample c := by
  obtain ⟨C,D,u,d,h⟩ := fraction b k
  refine ⟨C,u,?_⟩
  intro c s Y
  apply VariableDisk.repeated d
  rw [frequently_atTop]
  intro N
  obtain ⟨n,⟨E,t,l,g⟩,p⟩ := (Y.and_eventually (eventually_ge_atTop (b*N))).exists
  obtain ⟨H,v,_,r⟩ := h s l E g
  have f : N < t := lt_of_not_ge fun w ↦
    (show b*N < b*t by omega).not_ge (Nat.mul_le_mul_left b w)
  exact ⟨period H-1,by omega,H,by omega,r⟩

public theorem fraction_failure (b : ℕ) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K →
        ∀ t : ℕ, n+1 ≤ b*t → ∃ j < t, ∃ z, (quad c)^[j] z = 0 ∧
          dist z c ≤ C*‖critical n c‖^2 := by
  obtain ⟨C,u,h⟩ := fraction_coverage b k
  refine ⟨C,u,?_⟩
  intro c s f
  by_contra y
  apply f
  apply h s
  apply (not_eventually.mp y).mono
  intro n e
  push Not at e
  exact e

end
end MandelbrotArea.Periods.Surgery.RootFloor
