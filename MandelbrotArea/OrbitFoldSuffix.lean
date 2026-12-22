module

public import MandelbrotArea.OrbitFoldSegment
public import MandelbrotArea.OrbitFoldBlock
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
# Records give a lower bound for every preceding orbit point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

public lemma suffix (e : 0 < a) (h : RecordAt (score c a i) (n+m)) :
    a^m*‖dyn c (i+n)‖ ≤ ‖dyn c (i+(n+m))‖ := by
  have b := h n (Nat.le_add_right n m)
  rw [score,score,div_le_div_iff₀ (by positivity) (by positivity),
    pow_add,mul_comm (a^n),← mul_assoc,mul_comm ‖dyn c (i+n)‖] at b
  exact le_of_mul_le_mul_right b (by positivity)

public lemma floor (s : InfiniteReturns c) (ha : 1 < a) (hu : 0 < u)
    (b : 1 ≤ B) (e : ∀ i m : ℕ, ‖dyn c (i+m)‖ ≤ B*(a*u)^m*‖dyn c i‖)
    (h : RecordAt (score c a i) (n+(m+1))) :
    1/(2*B)/u^m ≤ ‖critical (i+n) c‖ := by
  have A := zero_lt_one.trans ha
  have B' := zero_lt_one.trans_le b
  have f := suffix A h
  rw [show i+(n+(m+1)) = i+n+1+m by omega] at f
  have j := f.trans (e (i+n+1) m)
  rw [next,pow_succ,mul_pow] at j
  have dn := norm_pos_iff.mpr (s.nonzero (i+n))
  field_simp
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos A m) dn)
  nlinarith only [j,mul_le_mul_of_nonneg_right ha.le (mul_pos (pow_pos A m) dn).le]
end OrbitFold
end
end MandelbrotArea.Periods
