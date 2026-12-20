module

public import MandelbrotArea.SurgeryRootFloorRingInverse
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
# Uniform disks with only the initial block tested at twice the final radius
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
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- A factor of two in the first block, with a fixed lower floor
only in the middle. The inverse radius has no derivative condition. -/
public theorem fraction_disk (b : ℕ) (v : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting →
      n+1 ≤ b*t → (∀ i < t, 2*‖critical n c‖ ≤ ‖critical i c‖) →
      (∀ i : ℕ, t ≤ i → i+t < n → μ*‖critical n c‖ ≤ ‖critical i c‖) →
      Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨δ,p,a,f⟩ := ring_inverse b (lt_min one_pos v) (min_le_left ..) one_pos le_rfl
  refine ⟨δ/2,by positivity,by linarith only [a],?_⟩
  intro c n t s j h Y
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply f s (half_pos P) j
  · unfold OnRing
    constructor <;> linarith only [P]
  · intro i x
    linarith only [h i x]
  intro i x y
  linarith only [Y i x y,mul_le_mul_of_nonneg_right (min_le_right 1 μ) P.le,
    mul_pos v P]

/-- The half-orbit test leaves the last part entirely unrestricted. -/
public theorem half_orbit_disk :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      (∀ i < (n+1)/2, 2*‖critical n c‖ ≤ ‖critical i c‖) →
      Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨δ,p,a,f⟩ := ring_inverse 3 one_pos le_rfl one_pos le_rfl
  refine ⟨δ/2,by positivity,by linarith only [a],?_⟩
  intro c n s h
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  by_cases w : n = 0
  · subst n
    exact Backward.trivial_inverse c (by positivity)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply f s (half_pos P) (show n+1 ≤ 3*((n+1)/2) by omega)
  · unfold OnRing
    constructor <;> linarith only [P]
  · intro i x
    linarith only [h i x]
  intro i x y
  omega

end
end MandelbrotArea.Periods.Surgery.RootFloor
