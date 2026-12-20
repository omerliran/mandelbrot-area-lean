module

public import MandelbrotArea.SurgeryRootFloorSecondVisit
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
# Clearance only through the first half of the orbit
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

/-- A nearby predecessor always produces a short preimage.
One may use either the prefix ending at that predecessor or
the gap from it to the terminal time. -/
public theorem half_root (s : c ∉ attracting) (u : i < n)
    (a : ‖critical i c‖ ≤ r) (b : ‖critical n c‖ ≤ r) :
    ∃ z ∈ zeros c ((n-1)/2), dist z c ≤ 9*scaleCost*r^2 := by
  by_cases h : i ≤ (n-1)/2
  · obtain ⟨z,⟨j,l,e⟩,d⟩ := first_root s i
    refine ⟨z,⟨j,l.trans h,e⟩,d.trans ?_⟩
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) a 2) (sq_nonneg _)
    · linarith only [Span.scale_one]
    · linarith only [Span.scale_one]
  obtain ⟨z,⟨j,l,e⟩,d⟩ := between_visits s u a b
  exact ⟨z,⟨j,by omega,e⟩,d⟩

/-- Clearance through half the orbit forces depth against all
earlier times, independently of any derivative or record condition. -/
public theorem half_depth (s : c ∉ attracting) (t : 1 ≤ T)
    (a : ∀ z ∈ zeros c ((n-1)/2), 9*scaleCost*(T*‖critical n c‖)^2 < dist z c) :
    Contacts.Deep c n T := by
  intro i j
  by_contra! h
  obtain ⟨z,e,d⟩ := half_root s j h.le (le_mul_of_one_le_left (norm_nonneg _) t)
  exact d.not_gt (a z e)

public theorem half_component (k : 1 ≤ K) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ K →
      (∀ z ∈ zeros c ((n-1)/2), T*‖critical n c‖^2 < dist z c) →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨L,D,l,d,h⟩ := ExteriorLift.exact_period k
  have q : 1 ≤ L := by linarith only [l]
  have w : 1 ≤ 9*scaleCost := by linarith only [Span.scale_one]
  refine ⟨9*scaleCost*L^2,D,one_le_mul_of_one_le_of_one_le w (one_le_pow₀ q),d,?_⟩
  intro c n s u l g
  apply h s u l
  exact half_depth s q fun z e ↦ by rw [mul_pow,← mul_assoc];exact g z e

end
end MandelbrotArea.Periods.Surgery.RootFloor
