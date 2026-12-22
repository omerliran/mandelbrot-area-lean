module

public import MandelbrotArea.SurgeryMeanReturnReverse
public import MandelbrotArea.ContactCoverage
public import MandelbrotArea.ContactResolution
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Controlling a return by separate polynomial coefficient inequalities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Individual coefficient bounds, with no sum of absolute values in the test.
Each inequality can equivalently be squared. -/
@[expose] public def Low (x : ℂ) (n : ℕ) (R : ℝ) :=
  ∀ j ≤ (LocalSize.dynP x n).natDegree,
    ‖(LocalSize.dynP x n).coeff j‖ * (4*R)^j ≤ 64

public theorem Low.price (s : Low x n R) :
    LocalSize.price x n (2*R) ≤ 128 := by
  let m := (LocalSize.dynP x n).natDegree + 1
  refine le_trans (b:=∑ j ∈ Finset.range m, 64*(1/2:ℝ)^j) ?_ ?_
  · apply Finset.sum_le_sum
    intro j b
    have h := s j (Nat.le_of_lt_succ (Finset.mem_range.mp b))
    rw [show 2*R = 4*R*(1/2) by ring, mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg,div_div_eq_mul_div]
    linarith [show 0 ≤ (1/2:ℝ)^m by positivity]

public theorem Low.sphere (s : Low x n R)
    (h : z ∈ sphere x (2*R)) : ‖dyn z n‖ ≤ 128 :=
  (LocalSize.price_bound h n).trans s.price
end Isolated

end
end MandelbrotArea.Periods.Surgery
