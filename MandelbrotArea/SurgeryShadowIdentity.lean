module

public import MandelbrotArea.SurgeryOneTail
public import MandelbrotArea.RimReturnPlaneLoadCoverage
public import MandelbrotArea.SurgeryRootFloorDiskSpeed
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
/-!
# A change of variable for a quadratic recurrence with errors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}

@[expose] public def straight (b z : ℂ) : ℂ := z / (1+b*z)

public lemma straight_step (e : y = z+g*z^2+d)
    (p : 1+b*z ≠ 0) (q : 1+(b+g)*y ≠ 0) :
    straight (b+g) y - straight b z =
      (d*(1-g*z)-g^2*z^3)/((1+b*z)*(1+(b+g)*y)) := by
  unfold straight
  rw [div_sub_div _ _ q p,mul_comm (1+b*z),div_left_inj' (mul_ne_zero q p),e]
  ring

public lemma bottom (h : ‖b‖ ≤ 1) (f : ‖z‖ ≤ 1/4) : 3/4 ≤ ‖1+b*z‖ := by
  have a := norm_sub_norm_le (1:ℂ) (-(b*z))
  rw [sub_neg_eq_add,norm_neg,norm_one,norm_mul] at a
  linarith only [a,mul_le_mul h f (norm_nonneg _) zero_le_one]

public lemma enter (h : ‖b‖ ≤ 1) (f : ‖z‖ ≤ 1/4) :
    ‖straight b z‖ ≤ 2*‖z‖ := by
  have l := bottom h f
  rw [straight,norm_div,div_le_iff₀ (by linarith only [l])]
  linarith only [mul_le_mul_of_nonneg_left l (norm_nonneg z),norm_nonneg z]

public lemma leave (h : ‖b‖ ≤ 1) (f : ‖z‖ ≤ 1/4)
    (p : ‖straight b z‖ ≤ r) (e : 0 ≤ r) : ‖z‖ ≤ r*(1+‖z‖) := by
  have l := bottom h f
  rw [straight,norm_div,div_le_iff₀ (by linarith only [l])] at p
  apply p.trans
  apply mul_le_mul_of_nonneg_left _ e
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_one]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) h)
end Shadow

end
end MandelbrotArea.Periods.Surgery
