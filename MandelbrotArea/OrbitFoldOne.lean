module

public import MandelbrotArea.OrbitFoldSegment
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
# Recover a derivative comparison across one squaring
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

public lemma step_eq (c : ℂ) (i l : ℕ) :
    dist (critical (i+1) c) (critical (i+1+l) c) =
      dist (critical i c) (critical (i+l) c)*‖critical i c+critical (i+l) c‖ := by
  rw [show i+1+l=i+l+1 by omega,dist_eq_norm,dist_eq_norm,← norm_mul]
  simp only [critical_eq,iterate_succ_apply',quad]
  congr 1
  ring

public lemma retain (e : 0 < ‖x‖) (h : 0 < δ) (a : 1 < v)
    (b : δ*‖x‖^k ≤ ‖x+y‖)
    (d : v*(dist x y*‖x+y‖) ≤ (v-1)*δ*‖x‖^(k+1)) :
    2*‖x‖ ≤ v*‖x+y‖ := by
  have V := zero_lt_one.trans a
  have t : v*dist x y ≤ (v-1)*‖x‖ := by
    apply le_of_mul_le_mul_right _ (mul_pos h (pow_pos e k))
    calc
      _ ≤ v*dist x y*‖x+y‖ := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := mul_assoc _ _ _
      _ ≤ _ := d
      _ = _ := by rw [pow_succ];ring
  have w := norm_add_le (x-y) (x+y)
  rw [show x-y+(x+y)=2*x by ring,norm_mul,Complex.norm_ofNat,← dist_eq_norm] at w
  nlinarith only [t,mul_le_mul_of_nonneg_left w V.le,
    mul_nonneg (sub_nonneg.mpr a.le) e.le]
end OrbitFold
end
end MandelbrotArea.Periods
