module

public import MandelbrotArea.SurgeryShadowLinear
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
# A direction common to the full parameter circle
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
variable {F : ℂ → ℂ}

@[expose] public def axis (x : ℂ) : ℂ := (‖x‖:ℂ)/x

public lemma axis_unit (e : x ≠ 0) : ‖axis x‖ = 1 := by
  rw [axis,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr e)]

public lemma line_project (p : 0 < R) (m : a ∈ sphere c R)
    (u : deriv (critical n) c ≠ 0) :
    projection R c (axis (deriv (critical n) c)) a (line c a n-critical n c) =
      R*‖deriv (critical n) c‖ := by
  have t : a-c ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (p.trans_eq (mem_sphere.mp m).symm))
  rw [projection,line,add_sub_cancel_left,mul_div_cancel_left₀ _ t,
    mul_assoc,axis,div_mul_cancel₀ _ u,← Complex.ofReal_mul,Complex.ofReal_re]

public lemma line_cap (m : a ∈ sphere c R)
    (b : R*‖deriv (critical n) c‖ = 4*‖critical n c‖) :
    ‖line c a n‖ ≤ 5*‖critical n c‖ := by
  rw [line]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,← dist_eq_norm,mem_sphere.mp m,b]
  linarith
end Shadow

end
end MandelbrotArea.Periods.Surgery
