module

public import MandelbrotArea.OrbitFoldControl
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

import all MandelbrotArea.Rate

/-!
# The choice of radius works at every depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

namespace Control

variable (ctl : Control c k δ B a u v R)
include ctl

public lemma recover (h : RecordAt (score c a i) (n+(m+1)))
    (b : δ*‖critical (i+n) c‖^k ≤ ‖critical (i+n) c+critical (i+n+l) c‖)
    (D : dist (critical (i+n+1) c) (critical (i+n+1+l) c)*(u^(k+1))^m ≤ R) :
    2*‖critical (i+n) c‖ ≤ v*‖critical (i+n) c+critical (i+n+l) c‖ := by
  have U := zero_lt_one.trans ctl.slack
  have V := zero_lt_one.trans ctl.loss
  have Q := ctl.delta
  have T := zero_lt_one.trans_le ctl.coeff
  have p := floor ctl.returns ctl.base U ctl.coeff ctl.upper h
  apply retain (norm_pos_iff.mpr (ctl.returns.no_center (i+n))) Q ctl.loss b
  rw [← step_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) p (k+1)) (mul_nonneg (sub_nonneg.mpr ctl.loss.le) Q.le))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),
    ← pow_mul u m,mul_comm m,pow_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left D V.le).trans ctl.small

end Control
end OrbitFold
end
end MandelbrotArea.Periods
