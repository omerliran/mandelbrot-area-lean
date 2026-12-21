module

public import MandelbrotArea.SurgeryRotationProduct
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
# All powers in the absolute coefficient norm
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def rowPower (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun i ↦ if i=0 then 1 else 0
  | k+1 => convolveRows (rowPower a k) a

public lemma row_sum (h : Summable a) (k : ℕ) : Summable (rowPower a k) := by
  induction k with
  | zero => exact (hasSum_ite_eq 0 (1:ℂ)).summable
  | succ k ih => exact convolve_sum ih h

public lemma row_size (h : Summable a) (k : ℕ) : size (rowPower a k) ≤ size a ^ k := by
  induction k with
  | zero => simp [size,rowPower,apply_ite norm]
  | succ k ih =>
    rw [rowPower,pow_succ]
    exact (convolve_size (row_sum h k) h).trans
      (mul_le_mul_of_nonneg_right ih (size_nonneg _))

public lemma row_value (h : Summable a) (p : ‖z‖ ≤ 1) (k : ℕ) :
    analyticSum (rowPower a k) z = (analyticSum a z)^k := by
  induction k with
  | zero => simp [analyticSum,rowPower,mul_ite]
  | succ k ih => rw [rowPower,convolve_value (row_sum h k) h p,ih,pow_succ]
end Phase

end
end MandelbrotArea.Periods.Susceptibility
