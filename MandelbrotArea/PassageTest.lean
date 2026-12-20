module

public import MandelbrotArea.PassageThird
public import MandelbrotArea.Moments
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
# An exterior necessary condition for a finite radial value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}
/-- A necessary upper bound on any asserted value for the attracting area,
using only the exterior Laurent coefficients. -/
public theorem radial_test (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2 * (a:ℂ)) :
    ∃ᶠ k : ℕ in atTop, a < π * ((factor (start k):ℝ) - 1/(10^6*(k:ℝ)^3)) := by
  have v := moment_zero
  simp only [moment,pow_zero,one_mul] at v
  have q := Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0)
    (h.symm.trans v))
  rw [q]
  exact area_upper.mono (fun _ t ↦
    (measureReal_mono all_subset Interior.finite_M).trans_lt t)

end
end MandelbrotArea.Passage
