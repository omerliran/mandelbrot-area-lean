module

public import MandelbrotArea.ParameterWindowVolume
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
# Avoidance at a variable fraction of the local parameter radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

@[expose] public def cluster (n : ℕ) (s : ℝ) :=
  ⋃ H ∈ family n, ball (mark H) (s*(size n (mark H)/8))

public theorem area (n : ℕ) (h : 0 ≤ s) :
    volume (cluster n s) ≤ ENNReal.ofReal (s^2*(3*(n:ℝ)+2))*volume (ball (0:ℂ) 3) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have e (H : ↑components) :
      volume (ball (mark H) (s*(size n (mark H)/8))) = ENNReal.ofReal s^2*volume (disk n H) := by
    rw [disk,Complex.volume_ball,Complex.volume_ball,ENNReal.ofReal_mul h,mul_pow,mul_assoc]
  simp_rw [e]
  rw [← Finset.mul_sum,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow h,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,mul_assoc]
  apply mul_le_mul' le_rfl
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using budget n

public theorem avoid (h : x ∉ cluster n s) (r : 0 ≤ s) (b : s ≤ 1)
    (t : period H ≤ n) : s*size n x ≤ 9*dist x (mark H) := by
  have w : s*(size n (mark H)/8) ≤ dist x (mark H) :=
    le_of_not_gt fun e ↦ h (mem_iUnion₂.mpr ⟨H,family_iff.mpr t,mem_ball.mpr e⟩)
  linarith only [w,mul_le_mul_of_nonneg_left (compare n x (mark H)) r,
    mul_le_of_le_one_left (dist_nonneg (x:=x) (y:=mark H)) b]
end Window
end
end MandelbrotArea.Periods
