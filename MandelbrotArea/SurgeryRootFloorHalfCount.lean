module

public import MandelbrotArea.SurgeryRootFloorHalfForward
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
# Exact count tests from a varying derivative and half an orbit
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

open ExteriorLift.Free

/-- The derivative can grow along the selected sequence. Only
the first half of the critical values is inspected at each time. -/
public theorem half_count :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 1 ≤ Φ t) ∧
    ∀ {c : ℂ} {K : ℝ}, c ∉ attracting → 0 < K →
      (∀ᶠ N : ℕ in atTop, ∃ I : Finset ℕ, I.card = N ∧
        ∀ n ∈ I, 0 < n ∧ ‖dyn c (n+1)‖^2 ≤ K*N ∧
        ∀ j < (n+1)/2, Φ ‖dyn c (n+1)‖*‖critical n c‖ < ‖critical j c‖) →
      Ample c := by
  obtain ⟨Φ,h,u,Λ,H,G⟩ := half_forward
  refine ⟨Φ,h,u,?_⟩
  intro c K s p q
  apply H.frequency s p
  filter_upwards [q] with N e
  obtain ⟨I,a,g⟩ := e
  refine ⟨I,a,?_⟩
  intro n l
  obtain ⟨b,d,w⟩ := g n l
  exact ⟨b,d,G s w⟩

public theorem half_sequence :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 1 ≤ Φ t) ∧
    ∀ {c : ℂ} {K : ℝ} {n : ℕ → ℕ}, c ∉ attracting → 0 < K →
      Injective n → (∀ i, 0 < n i) →
      (∀ i, ‖dyn c (n i+1)‖^2 ≤ K*((i:ℝ)+1)) →
      (∀ i, ∀ j < (n i+1)/2, Φ ‖dyn c (n i+1)‖*‖critical (n i) c‖ < ‖critical j c‖) →
      Ample c := by
  obtain ⟨Φ,h,u,Λ,H,G⟩ := half_forward
  exact ⟨Φ,h,u,fun s p l t A g ↦ H.sequence s p l t A (fun i ↦ G s (g i))⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
