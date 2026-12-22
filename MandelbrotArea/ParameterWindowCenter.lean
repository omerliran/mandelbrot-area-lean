module

public import MandelbrotArea.ParameterWindowRadius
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Derivative and separation bounds inside the finite parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

@[expose] public def mark (H : ↑components) := (central H).val

public lemma injective : Injective mark := by
  intro H V e
  rw [← central_spec H,← central_spec V]
  exact congrArg componentOf (Subtype.ext e)

public lemma inside (H : ↑components) : mark H ∈ H.val := by
  have h := jac_pos H
  exact (center_estimate H).1 (mem_ball_self (by positivity))

public lemma member (H : ↑components) : mark H ∈ M :=
  component_sub H (inside H)

public lemma apart (e : V ≠ H) : 1 ≤ 4 * jac H * dist (mark V) (mark H) := by
  have a := jac_pos H
  have t : mark V ∉ H.val := fun h ↦ disjoint_left.mp
    (components_disjoint V.property H.property (fun f ↦ e (Subtype.ext f))) (inside V) h
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  exact le_of_not_gt fun h ↦ t ((center_estimate H).1 (mem_ball.mpr h))

public lemma dyn_bound (h : dist y x < size n x) (t : i ≤ n) :
    ‖dyn y i‖ ≤ 6^i := by
  induction i with
  | zero => simp [dyn,orbit]
  | succ i ih =>
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat,pow_succ']
    exact mul_le_mul (by linarith only [bounded h i (by omega)]) (ih (by omega))
      (norm_nonneg _) (by norm_num)
end Window
end
end MandelbrotArea.Periods
